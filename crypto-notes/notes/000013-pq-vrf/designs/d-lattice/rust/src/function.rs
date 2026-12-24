//! The function itself (SPEC.md §4).
//!
//! The input hashes to a vector b modulo Q. The *value* w is the first m coefficients of ⟨b, k⟩,
//! and the output is a hash of the leading digits of J·w.

use crate::hash::{self, InputHash};
use crate::keys::{PublicKey, SecretKey};
use crate::pack::pack;
use crate::params::{COFACTOR, DIGIT_BITS, MAX_QUOTIENT, RANKS, SCALARS, VALUE_BITS};
use crate::ring::{DEGREE, Poly};
use crate::u256::U256;

/// m scalars modulo Q.
pub(crate) type Value = [U256; SCALARS];

/// The length of a scalar's encoding.
pub(crate) const SCALAR_BYTES: usize = 25;

// Each coefficient of b is split into limbs, short enough that Dot needs no carries until its end.
const LIMB_BITS: u32 = 25;
const LIMBS: usize = 8;
const _: () = assert!(8 * SCALAR_BYTES as u32 == VALUE_BITS && LIMBS as u32 * LIMB_BITS == VALUE_BITS);
const _: () = assert!((RANKS[6] * DEGREE) as i64 * (MAX_QUOTIENT as i64) < 1 << (63 - LIMB_BITS));

/// The 32 pseudorandom bytes that a key assigns to an input.
///
/// Comparing two outputs with `==` does not take constant time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Output([u8; 32]);

impl Output {
    /// The output's bytes.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl SecretKey {
    /// Computes the output without a proof. This is Evaluate (SPEC.md §4).
    ///
    /// Unlike [`prove`](Self::prove), its timing does not depend on the output.
    #[inline(never)]
    pub fn evaluate(&self, input: &[u8]) -> Output {
        vrf_primitives::set_flags!();
        let input = HashedInput::new(self.public_key(), input);
        input.output(&input.dot(&self.k))
    }
}

/// An input, hashed together with a public key.
pub(crate) struct HashedInput {
    pub hash: InputHash,
    /// Each element of b, as one polynomial for each limb.
    b: Vec<[Poly; LIMBS]>,
}

impl HashedInput {
    pub fn new(key: &PublicKey, input: &[u8]) -> Self {
        let hash = key.hash.with_input(input);
        let mut stream = hash.stream(hash::INPUT, &[]);
        let mut b = vec![[[0; DEGREE]; LIMBS]; RANKS[6]];
        for k in 0..RANKS[6] * DEGREE {
            let mut bytes = [0; 32];
            stream.fill(&mut bytes[..SCALAR_BYTES]);
            let coefficient = U256::from_le_bytes(&bytes);
            for limb in 0..LIMBS {
                let bits = coefficient.bits(limb as u32 * LIMB_BITS, LIMB_BITS);
                b[k / DEGREE][limb][k % DEGREE] = bits as i32;
            }
        }
        Self { hash, b }
    }

    /// Dot(z), for coefficients of size at most p.
    pub fn dot(&self, z: &[Poly]) -> Value {
        let mut sums = [[0; LIMBS]; SCALARS];
        for l in 0..RANKS[6] {
            for i in 0..SCALARS {
                let column = coefficient_map(&z[l], i);
                for limb in 0..LIMBS {
                    sums[i][limb] += inner_product(&self.b[l][limb], &column);
                }
            }
        }
        let mut value = [U256::ZERO; SCALARS];
        for i in 0..SCALARS {
            value[i] = join_limbs(&sums[i]);
        }
        value
    }

    /// Out(w).
    pub fn output(&self, value: &Value) -> Output {
        let mut digits = [0; SCALARS];
        for i in 0..SCALARS {
            digits[i] = scale_to_digits(value[i]).bits(0, DIGIT_BITS) as i64;
        }
        let mut packed = Vec::new();
        pack(&mut packed, &digits, DIGIT_BITS as usize);
        let mut output = [0; 32];
        self.hash.stream(hash::OUTPUT, &packed).fill(&mut output);
        Output(output)
    }
}

/// ⌊2^β·J·w/Q⌋, with no reduction modulo Q. Its low β bits are the scalar's digits.
pub(crate) fn scale_to_digits(w: U256) -> U256 {
    (w * U256::from(COFACTOR)) >> (VALUE_BITS - DIGIT_BITS)
}

/// The vector whose inner product with any f is coefficient `i` of f·z.
fn coefficient_map(z: &Poly, i: usize) -> Poly {
    let mut map = [0; DEGREE];
    for n in 0..i + 1 {
        map[n] = z[i - n];
    }
    for n in i + 1..DEGREE {
        map[n] = -z[DEGREE + i - n];
    }
    map
}

fn inner_product(a: &Poly, b: &Poly) -> i64 {
    let mut sum = 0;
    for n in 0..DEGREE {
        sum += a[n] as i64 * b[n] as i64;
    }
    sum
}

fn join_limbs(sums: &[i64; LIMBS]) -> U256 {
    let mut total = U256::ZERO;
    for limb in 0..LIMBS {
        total = (total << LIMB_BITS) + U256::from(sums[LIMBS - 1 - limb]);
    }
    total.truncate(VALUE_BITS)
}
