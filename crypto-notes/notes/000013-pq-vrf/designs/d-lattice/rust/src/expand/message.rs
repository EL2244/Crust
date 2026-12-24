//! The 128 tests, their first message and its challenge.
//!
//! Test j has the integer challenge c\[j\] and the response z_j = y_j + c\[j\]·k. It commits to the
//! leading digits of two linear functions of the mask y_j, which the verifier recomputes from the
//! response. The *binding cells* tie the response to a single k, and the *value cells* show that
//! the claim is close to Dot(k).

use super::fan::{fan, round};
use crate::claim::Claim;
use crate::ct::{Choice, RangeChecks};
use crate::function::{HashedInput, SCALAR_BYTES};
use crate::hash;
use crate::keys::PublicKey;
use crate::params::{BINDING_ROWS, SCALARS, SLACK_BITS, TESTS};
use crate::ring::{DEGREE, Poly};
use crate::u256::U256;

const BINDING_CELL_BYTES: usize = 3;
const BYTES_PER_TEST: usize = BINDING_ROWS * DEGREE * BINDING_CELL_BYTES + SCALARS * SCALAR_BYTES;

pub struct FirstMessage {
    pub bytes: Vec<u8>,
    /// Whether every rounding kept out of its guard band (SPEC.md §7, step 5). This protects the
    /// prover's key, and the verifier ignores it.
    pub guard_passed: Choice,
}

/// Runs Fan and the tests on the result of Stretch, in constant time. The tests show that under
/// this key, this input's value is close to this claim.
pub fn first_message(
    key: &PublicKey,
    input: &HashedInput,
    claim: &Claim,
    c: &Poly,
    stretched: Vec<Poly>,
) -> FirstMessage {
    let mut guard = RangeChecks::new();
    let responses = fan(key, c, stretched, &mut guard);

    let length = claim.as_bytes().len();
    let mut bytes = Vec::with_capacity(2 + length + TESTS * BYTES_PER_TEST);
    bytes.extend_from_slice(&(length as u16).to_le_bytes());
    bytes.extend_from_slice(claim.as_bytes());
    for j in 0..TESTS {
        binding_cells(&mut bytes, key, c[j], &responses[j], &mut guard);
    }
    for j in 0..TESTS {
        value_cells(&mut bytes, input, claim, c[j], &responses[j], &mut guard);
    }
    FirstMessage { bytes, guard_passed: guard.passed() }
}

/// Appends ⌊φ_j/Δ⌋, where φ_j = c\[j\]·t₇ + A₇·z_j.
fn binding_cells(bytes: &mut Vec<u8>, key: &PublicKey, c: i32, z: &[Poly], guard: &mut RangeChecks) {
    let mut constant = [0; DEGREE];
    constant[0] = c;
    let phase = key.phase(6, constant, z);
    for row in 0..BINDING_ROWS {
        let cells = round(&phase[row], c & 1, guard);
        let mut encoded = [0; DEGREE * BINDING_CELL_BYTES];
        for n in 0..DEGREE {
            let cell = cells[n] as u32;
            encoded[3 * n] = cell as u8;
            encoded[3 * n + 1] = (cell >> 8) as u8;
            encoded[3 * n + 2] = (cell >> 16) as u8;
        }
        bytes.extend_from_slice(&encoded);
    }
}

/// Appends ψ_j = Dot(z_j) − c\[j\]·v, rounded down to a multiple of G·U.
fn value_cells(
    bytes: &mut Vec<u8>,
    input: &HashedInput,
    claim: &Claim,
    c: i32,
    z: &[Poly],
    guard: &mut RangeChecks,
) {
    let unit_bits = claim.unit_bits();
    let dot = input.dot(z);
    for i in 0..SCALARS {
        let psi = dot[i] - claim.centres()[i] * U256::from(c as i64);
        let cell = psi.round_down(unit_bits + SLACK_BITS);
        bytes.extend_from_slice(&cell.to_le_bytes()[..SCALAR_BYTES]);

        // The claim errs by at most U/2, so this guard counts in half units.
        let half_units = psi.bits(unit_bits - 1, SLACK_BITS + 1) as i32;
        guard.keeps_from_ends(half_units, c & 1, 2 << SLACK_BITS);
    }
}

pub fn challenge(input: &HashedInput, message: &FirstMessage) -> Challenge {
    let mut bits = [0; TESTS / 8];
    input.hash.stream(hash::CHALLENGE, &message.bytes).fill(&mut bits);
    Challenge(bits)
}

/// One bit for each test.
pub struct Challenge(pub [u8; TESTS / 8]);

impl Challenge {
    /// Bit `j`, which the prover must keep secret in case it drops the attempt.
    pub fn bit(&self, j: usize) -> Choice {
        Choice::odd((self.0[j / 8] >> (j % 8)) as u64)
    }

    /// Whether the coefficients of a public c have these bits as their parities.
    pub fn is_answered_by(&self, c: &Poly) -> bool {
        let mut all = true;
        for j in 0..TESTS {
            all &= self.bit(j).declassify() == (c[j] & 1 == 1);
        }
        all
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::SecretKey;
    use crate::params::RANKS;

    #[test]
    fn each_parity_must_match_its_bit() {
        let challenge = Challenge([0x35; TESTS / 8]);
        let answer: Poly = std::array::from_fn(|j| ((0x35 >> (j % 8)) & 1) - 2 * (j as i32 % 3));
        assert!(challenge.is_answered_by(&answer));
        for j in 0..TESTS {
            let mut other = answer;
            other[j] += 1;
            assert!(!challenge.is_answered_by(&other));
        }
    }

    /// With z = 0 the phase is -c times the centre, whose low bits the claim sets.
    #[test]
    fn the_guard_on_values_keeps_one_half_unit_from_the_top() {
        let input = HashedInput::new(SecretKey::from_seed(&[0; 32]).public_key(), &[]);
        for scalar in 0..SCALARS {
            for (low, c, passes) in [(0, 1, false), (1, 1, true), (0, -1, true), (0, 2, true)] {
                let mut bytes = [0x57; 12 * SCALARS];
                bytes[12 * scalar..][..2].copy_from_slice(&[low, 0]);
                let (claim, mut guard) = (Claim::from_bytes(&bytes).unwrap(), RangeChecks::new());
                value_cells(&mut Vec::new(), &input, &claim, c, &[[0; DEGREE]; RANKS[6]], &mut guard);
                assert_eq!(guard.passed().declassify(), passes);
            }
        }
    }
}
