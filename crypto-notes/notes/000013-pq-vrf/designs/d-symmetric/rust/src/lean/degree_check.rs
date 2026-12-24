//! The third message (`proofs.md`, §1).
//!
//! Let φ be a random combination of the constraints of degree d. Then `Δ^d·φ(w + v/Δ)` is a
//! polynomial in Δ whose leading coefficient is `φ(w)`, and the verifier can evaluate it from the
//! tags. The prover claims that
//!
//! ```text
//! A(Δ) = Δ^d·φ(w + v/Δ) + Σ_m Δ^(d−2−m)·(tag of mask m)
//! ```
//!
//! has degree below d. The masks are in the order of `lean.c`, which reverses that of `proofs.md`.

use super::transcript::Transcript;
use super::{DEGREE_MASKS, MASKS};
use crate::ascon::{DEGREE, RoundConstraints, WitnessBits};
use crate::primitives::field::Gf128;

/// The polynomial `A`.
pub struct Polynomial {
    /// The coefficients from Δ^(d−1) down to Δ, which are sent.
    pub coefficients: [Gf128; DEGREE - 1],
    /// The constant term, which is hashed but not sent.
    pub constant: Gf128,
}

impl Polynomial {
    pub fn prove(
        transcript: &Transcript,
        constraints: &RoundConstraints,
        witness: &WitnessBits,
        witness_intercepts: &[Gf128],
        masks: &[Gf128; MASKS],
        mask_intercepts: &[Gf128; MASKS],
    ) -> Self {
        // With t = 1/Δ, the coefficients of t, …, t^d in φ(w + v·t) are those of Δ^(d−1), …, 1.
        let weights = transcript.weights(RoundConstraints::COUNT);
        let mut all = [Gf128::ZERO; DEGREE];
        for i in 0..DEGREE {
            let mut point = Vec::with_capacity(WitnessBits::LEN);
            for k in 0..WitnessBits::LEN {
                point.push(Gf128::from(witness.bit(k)) + witness_intercepts[k] * node(i));
            }
            let value = constraints.evaluate(&weights, &point);
            for j in 0..DEGREE {
                all[j] += value * Gf128::new(LAGRANGE_BASIS[i][j]);
            }
        }
        for m in 0..DEGREE_MASKS {
            all[m] += masks[m];
            all[m + 1] += mask_intercepts[m];
        }
        let mut coefficients = [Gf128::ZERO; DEGREE - 1];
        coefficients.copy_from_slice(&all[..DEGREE - 1]);
        Self {
            coefficients,
            constant: all[DEGREE - 1],
        }
    }

    /// The only polynomial with the claimed coefficients that fits the verifier's tags.
    pub fn recover(
        transcript: &Transcript,
        constraints: &RoundConstraints,
        coefficients: [Gf128; DEGREE - 1],
        witness_tags: &[Gf128],
        mask_tags: &[Gf128; MASKS],
        delta: Gf128,
    ) -> Self {
        let weights = transcript.weights(RoundConstraints::COUNT);
        let t = delta.invert();
        let mut point = Vec::with_capacity(WitnessBits::LEN);
        for k in 0..WitnessBits::LEN {
            point.push(witness_tags[k] * t);
        }
        let mut constant = constraints.evaluate(&weights, &point) * delta;
        for m in 0..DEGREE_MASKS {
            constant = (constant + coefficients[m]) * delta + mask_tags[m];
        }
        Self {
            coefficients,
            constant,
        }
    }
}

/// A value of t at which the prover evaluates. An honest witness also gives a root at zero.
fn node(i: usize) -> Gf128 {
    Gf128::new(i as u128 + 1)
}

/// For each node, the coefficients of t, …, t^d in the polynomial that is 1 there, and vanishes at
/// zero and at the other nodes.
#[rustfmt::skip]
const LAGRANGE_BASIS: [[u128; DEGREE]; DEGREE] = [
    [
        0x00000000000000000000000000000001, 0xbc71c71c71c71c71c71c71c71c71c741,
        0x6da95a95a95a95a95a95a95a95a95aa2, 0x1f94f94f94f94f94f94f94f94f94f940,
        0x8718ae7518ae7518ae7518ae7518ae35, 0x1f94f94f94f94f94f94f94f94f94f940,
        0x1f94f94f94f94f94f94f94f94f94f940, 0x00000000000000000000000000000000,
        0x4954cab354cab354cab354cab354ca96,
    ],
    [
        0x468d1a3468d1a3468d1a3468d1a346af, 0xceb7c520eb7c520eb7c520eb7c520ed2,
        0x24f94f94f94f94f94f94f94f94f94f86, 0xa4573a8c573a8c573a8c573a8c573add,
        0xb603b56e03b56e03b56e03b56e03b536, 0x3f29f29f29f29f29f29f29f29f29f280,
        0x1f94f94f94f94f94f94f94f94f94f940, 0xd13f1eebdad57cf489c5866c0e114238,
        0x4f150a5949b32bac78bc822405f0c1e8,
    ],
    [
        0x84f613d84f613d84f613d84f613d84b7, 0xcaf38164af38164af38164af38164a94,
        0x3b6db6db6db6db6db6db6db6db6db6c6, 0x32e98432e98432e98432e98432e9842b,
        0xa9974c21974c21974c21974c21974c76, 0x20bd0bd0bd0bd0bd0bd0bd0bd0bd0bc0,
        0x1f94f94f94f94f94f94f94f94f94f940, 0x9e2a14b293665758f17904480be183d0,
        0x4f150a5949b32bac78bc822405f0c1e8,
    ],
    [
        0x69d3a74e9d3a74e9d3a74e9d3a74e9e6, 0x186f21bc86f21bc86f21bc86f21bc863,
        0x17a17a17a17a17a17a17a17a17a17a1c, 0x6a0d60d60d60d60d60d60d60d60d60e2,
        0x7a409bf6409bf6409bf6409bf6409bca, 0x7e53e53e53e53e53e53e53e53e53e500,
        0x1f94f94f94f94f94f94f94f94f94f940, 0xd272dd593c406348a9b0efe72dd593af,
        0xc5e5c6ed0c154a4288703661a3912f5e,
    ],
    [
        0xde43790de43790de43790de43790de2e, 0x6e0947dae0947dae0947dae0947dae3f,
        0x0835835835835835835835835835835c, 0x718ae7518ae7518ae7518ae7518ae768,
        0x65d462b9d462b9d462b9d462b9d4628a, 0x61c71c71c71c71c71c71c71c71c71c40,
        0x1f94f94f94f94f94f94f94f94f94f940, 0x17971bb43055290a21c0d9868e44bcf1,
        0xc5e5c6ed0c154a4288703661a3912f5e,
    ],
    [
        0x66666666666666666666666666666654, 0xb3a8c573a8c573a8c573a8c573a8c529,
        0x6436bc9436bc9436bc9436bc9436bca7, 0x1b98f54398f54398f54398f54398f54e,
        0x32ec375aec375aec375aec375aec3743, 0x417a17a17a17a17a17a17a17a17a1780,
        0x1f94f94f94f94f94f94f94f94f94f940, 0x988d3be08d3be08d3be08d3be08d3baf,
        0x5eef0896ef0896ef0896ef0896ef08b8,
    ],
    [
        0x71c71c71c71c71c71c71c71c71c71c48, 0x8970970970970970970970970970974e,
        0x7ba245dba245dba245dba245dba245e7, 0x779a2cf79a2cf79a2cf79a2cf79a2ccd,
        0x2d78ce1578ce1578ce1578ce1578ce03, 0x5eeeeeeeeeeeeeeeeeeeeeeeeeeeeec0,
        0x1f94f94f94f94f94f94f94f94f94f940, 0xc6623376623376623376623376623317,
        0x5eef0896ef0896ef0896ef0896ef08b8,
    ],
    [
        0x2fe03f80fe03f80fe03f80fe03f80ff7, 0xd1f11603447cd6ef2a7bb59f1160342d,
        0x25532acd532acd532acd532acd532adf, 0x57393939393939393939393939393913,
        0x66234ef8234ef8234ef8234ef8234eca, 0x00000000000000000000000000000000,
        0x00000000000000000000000000000000, 0x77137a1e0d4666fca5a173bb9d0b4a44,
        0x9d4b0e91fe64445532e90f8783da2c98,
    ],
    [
        0xf1db55247003892ab6e3ff1db552477a, 0xf4a23cce17561bbc00b6e6b5dc331ef2,
        0x25532acd532acd532acd532acd532adf, 0x311a77c11a77c11a77c11a77c11a77d9,
        0x66234ef8234ef8234ef8234ef8234eca, 0x00000000000000000000000000000000,
        0x00000000000000000000000000000000, 0xea58748ff32222a997487c3c1ed166dc,
        0x9d4b0e91fe64445532e90f8783da2c98,
    ],
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_basis_interpolates() {
        for i in 0..DEGREE {
            for at in 0..DEGREE {
                let from_top = LAGRANGE_BASIS[i].into_iter().rev();
                let value = from_top.fold(Gf128::ZERO, |sum, c| (sum + Gf128::new(c)) * node(at));
                assert_eq!(value.bits(), u128::from(i == at));
            }
        }
    }
}
