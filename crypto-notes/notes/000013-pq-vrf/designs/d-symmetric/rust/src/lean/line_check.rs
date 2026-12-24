//! The second message (design, §2, "Residue masks", item 4).
//!
//! The verifier picks four random combinations of all the tags and all the quadratic constraints.
//! The prover states the line in Δ on which each lies, under a mask of its own. This replaces
//! FAEST's consistency check, and it also proves the quadratic constraints: on tags `q`, the
//! expression `q_a·q_b + q_c·Δ` is a line exactly if `w_a·w_b = w_c`.

use super::transcript::Transcript;
use super::{DEGREE_MASKS, LINES, MASKS};
use crate::ascon::{PRODUCT_CONSTRAINTS, WitnessBits, product_constraint};
use crate::primitives::field::Gf128;

/// What is combined: the witness, the masks, and one term for each quadratic constraint.
const TERMS: usize = WitnessBits::LEN + MASKS + PRODUCT_CONSTRAINTS;

pub struct Lines {
    /// The α of `proofs.md`, which is sent.
    pub slopes: [Gf128; LINES],
    /// The β of `proofs.md`, which is hashed but not sent.
    pub intercepts: [Gf128; LINES],
}

impl Lines {
    pub fn prove(
        transcript: &Transcript,
        witness: &WitnessBits,
        witness_intercepts: &[Gf128],
        masks: &[Gf128; MASKS],
        mask_intercepts: &[Gf128; MASKS],
    ) -> Self {
        let (w, v) = (witness, witness_intercepts);
        let mut slopes = Vec::with_capacity(TERMS);
        for i in 0..WitnessBits::LEN {
            slopes.push(Gf128::from(w.bit(i)));
        }
        slopes.extend_from_slice(masks);
        let mut intercepts = Vec::with_capacity(TERMS);
        intercepts.extend_from_slice(v);
        intercepts.extend_from_slice(mask_intercepts);
        for n in 0..PRODUCT_CONSTRAINTS {
            let (a, b, c) = product_constraint(n);
            slopes.push(v[a] * w.bit(b) + v[b] * w.bit(a) + v[c]);
            intercepts.push(v[a] * v[b]);
        }

        let weights = transcript.weights(LINES * TERMS);
        Self {
            slopes: combine(&weights, &slopes),
            intercepts: combine(&weights, &intercepts),
        }
    }

    /// The only lines with the claimed slopes that fit the verifier's tags.
    pub fn recover(
        transcript: &Transcript,
        slopes: [Gf128; LINES],
        witness_tags: &[Gf128],
        mask_tags: &[Gf128; MASKS],
        delta: Gf128,
    ) -> Self {
        let q = witness_tags;
        let mut terms = Vec::with_capacity(TERMS);
        terms.extend_from_slice(q);
        terms.extend_from_slice(mask_tags);
        for n in 0..PRODUCT_CONSTRAINTS {
            let (a, b, c) = product_constraint(n);
            terms.push(q[a] * q[b] + q[c] * delta);
        }
        let mut intercepts = combine(&transcript.weights(LINES * TERMS), &terms);
        for line in 0..LINES {
            intercepts[line] += slopes[line] * delta;
        }
        Self { slopes, intercepts }
    }
}

/// There is a row of weights for each line. In the columns of the last four masks, the identity
/// takes the place of the weights that were drawn.
fn combine(weights: &[Gf128], terms: &[Gf128]) -> [Gf128; LINES] {
    let (before, after) = (WitnessBits::LEN + DEGREE_MASKS, WitnessBits::LEN + MASKS);
    let mut sums = [Gf128::ZERO; LINES];
    for line in 0..LINES {
        let row = &weights[line * TERMS..(line + 1) * TERMS];
        sums[line] = Gf128::dot(&row[..before], &terms[..before])
            + terms[before + line]
            + Gf128::dot(&row[after..], &terms[after..]);
    }
    sums
}
