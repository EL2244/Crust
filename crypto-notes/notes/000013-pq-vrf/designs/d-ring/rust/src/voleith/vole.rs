//! From leaves to lines, as in FAEST.
//!
//! The prover holds the line w_c·X + v_c for each witness bit, and the verifier
//! its *tag*, which is its value at Δ. One linear map gives the intercepts from
//! the prover's rows, and the tags from the verifier's.

use super::challenge::Challenge;
use super::gadget::LIFT;
use super::tree::{LEAVES, SeedTree, Tape};
use crate::backend::BATCH;
use crate::circuit::WitnessBits;
use crate::params::{CHALLENGE_BITS, Digest, GROUPS, INDEX_BITS, WITNESS_BITS, WITNESS_WORDS};
use crate::primitives::bits::Bits;
use crate::primitives::field::Gf128;
use crate::primitives::secret::SecretBuffer;

/// Sums of the leaves' tapes.
pub struct TapeSums {
    /// For each group i and index bit t, the sum V_(i,t) over the leaves with that bit set.
    pub rows: SecretBuffer<Tape>,
    /// For each group, the sum over all its leaves.
    pub totals: SecretBuffer<Tape>,
}

impl TapeSums {
    /// Sums the leaves' tapes and lists their commitments by groups, in one pass.
    pub fn new(tree: &SeedTree) -> (Self, Vec<Digest>) {
        let mut rows = SecretBuffer::filled(Bits::zero(), CHALLENGE_BITS);
        let mut totals = SecretBuffer::filled(Bits::zero(), GROUPS);
        let mut pending = SecretBuffer::filled(Bits::zero(), INDEX_BITS + 1);
        // With spare room in this request, glibc keeps the pages from one proof to the next.
        let mut commitments = Vec::with_capacity(2 * LEAVES);
        for group in 0..GROUPS {
            sum_group(tree, group, &mut rows.0, &mut pending.0, &mut commitments);
            totals.0[group] = pending.0[INDEX_BITS];
        }
        (Self { rows, totals }, commitments)
    }

    /// The prover's corrections w + Σ r_j, one for each group.
    pub fn corrections(&self, witness: &WitnessBits) -> [WitnessBits; GROUPS] {
        let mut corrections = [*witness; GROUPS];
        for group in 0..GROUPS {
            corrections[group].xor_assign(&witness_part(&self.totals.0[group]));
        }
        corrections
    }

    /// Makes the verifier's rows V_(i,t) + Δ_(i,t)·w, by adding the corrected
    /// total wherever Δ has a one. That also cancels the hidden leaf's junk.
    pub fn correct(&mut self, corrections: &[WitnessBits; GROUPS], challenge: Challenge) {
        for row in 0..CHALLENGE_BITS {
            if (challenge.bits() >> row) & 1 == 1 {
                let group = row / INDEX_BITS;
                self.rows.0[row].xor_assign(&self.totals.0[group]);
                self.rows.0[row].xor_assign(&as_tape(&corrections[group]));
            }
        }
    }

    /// The intercept or tag of a witness bit: the remaindering map on its column.
    pub fn witness_tag(&self, column: usize) -> Gf128 {
        let mut sum = Gf128::ZERO;
        for row in 0..CHALLENGE_BITS {
            sum += Gf128(LIFT[row]).times_bit(self.rows.0[row].get(column));
        }
        sum
    }
}

/// Sums one group's tapes, and leaves their total in the last place of `pending`.
fn sum_group(
    tree: &SeedTree,
    group: usize,
    rows: &mut [Tape],
    pending: &mut [Tape],
    commitments: &mut Vec<Digest>,
) {
    for batch in 0..(1 << INDEX_BITS) / BATCH {
        let leaves = tree.leaves(group, BATCH * batch);
        for i in 0..BATCH {
            let index = BATCH * batch + i;
            accumulate(rows, group * INDEX_BITS, pending, index, leaves[i].tape);
            commitments.push(leaves[i].commitment);
        }
    }
}

/// Adds a group's next tape to its rows, which begin at `first`, in two additions on average.
///
/// As in a binary counter, `pending[t]` is the sum of a run of 2^t leaves that
/// awaits its right-hand neighbour. That neighbour's indices have bit t set.
#[inline]
fn accumulate(rows: &mut [Tape], first: usize, pending: &mut [Tape], index: usize, mut sum: Tape) {
    let mut t = 0;
    while (index >> t) & 1 == 1 {
        rows[first + t].xor_assign(&sum);
        sum.xor_assign(&pending[t]);
        t += 1;
    }
    pending[t] = sum;
}

/// The first ℓ bits of a tape.
pub fn witness_part(tape: &Tape) -> WitnessBits {
    let mut words = [0; WITNESS_WORDS];
    for i in 0..WITNESS_WORDS {
        words[i] = tape.0[i];
    }
    words[WITNESS_BITS / 64] &= (1 << (WITNESS_BITS % 64)) - 1;
    Bits(words)
}

/// A string of ℓ bits, padded with zeros.
fn as_tape(bits: &WitnessBits) -> Tape {
    let mut tape = Bits::zero();
    for i in 0..WITNESS_WORDS {
        tape.0[i] = bits.0[i];
    }
    tape
}
