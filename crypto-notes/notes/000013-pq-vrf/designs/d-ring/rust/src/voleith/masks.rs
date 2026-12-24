//! Residue masks, which are lines whose slopes are uniform in K.
//!
//! A slope u is chosen to fit the residues that the groups happen to give, so it
//! needs no corrections, and the tree shares uΔ modulo each p_i. The rest of uΔ
//! is a sum of products f_e(u)·g_e(Δ), as [`super::gadget`] explains. Each is
//! garbled in one bit for each mask, under two labels that differ by the witness.

use super::challenge::Challenge;
use super::gadget::{
    CHALLENGE_FORMS, LIFT, MASK_FORMS, MODULI, MODULUS, PRODUCT_WEIGHTS, RESIDUE_WEIGHTS,
};
use super::tree::Tape;
use super::vole::{TapeSums, witness_part};
use crate::circuit::WitnessBits;
use crate::oracle;
use crate::params::{CHALLENGE_BITS, Digest, GROUPS, INDEX_BITS, MASKS, PRODUCTS, WITNESS_BITS};
use crate::primitives::bits::{Bits, apply_form};
use crate::primitives::field::Gf128;
use crate::primitives::secret::{self, SecretBuffer};

/// For each product, one bit for each mask.
pub type ProductBits = [u64; PRODUCTS];

/// The prover's side of the masks.
pub struct Masks {
    pub slopes: [Gf128; MASKS],
    pub intercepts: [Gf128; MASKS],
    /// The bits γ_e = Hash(e, L_e) + Hash(e, L_e + w) + f_e(u), which are sent.
    pub garbled: ProductBits,
}

impl Masks {
    pub fn new(h0: &Digest, sums: &TapeSums, witness: &WitnessBits, coins: &[u8]) -> Self {
        let mut slopes = [Gf128::ZERO; MASKS];
        for mask in 0..MASKS {
            slopes[mask] = slope(sums, mask, coins[mask]);
        }

        let mut labels = labels(sums);
        let zero = oracle::labels(h0, &labels.0);
        for e in 0..PRODUCTS {
            labels.0[e].xor_assign(witness);
        }
        let one = oracle::labels(h0, &labels.0);
        let mut garbled = [0; PRODUCTS];
        for e in 0..PRODUCTS {
            garbled[e] = zero[e] ^ one[e] ^ factors(e, &slopes);
        }
        Self {
            slopes,
            intercepts: combine(sums, &zero),
            garbled,
        }
    }
}

/// The element with the residues that the groups give, and a quotient from the coin.
fn slope(sums: &TapeSums, mask: usize, coin: u8) -> Gf128 {
    let mut residues = 0;
    for group in 0..GROUPS {
        residues |= (residue(&sums.totals.0[group], mask) as u128) << (group * INDEX_BITS);
    }
    let quotient = coin as u128 % (1 << (128 - CHALLENGE_BITS));
    Gf128::subset_sum(&LIFT, residues) + Gf128(MODULUS) * Gf128(quotient)
}

/// The bits f_e(u), one for each mask.
fn factors(e: usize, slopes: &[Gf128; MASKS]) -> u64 {
    let mut bits = 0;
    for mask in 0..MASKS {
        bits |= apply_form(MASK_FORMS[e], slopes[mask].0) << mask;
    }
    bits
}

/// The verifier's tags uΔ + v, from its corrected sums.
pub fn tags(
    h0: &Digest,
    sums: &TapeSums,
    garbled: &ProductBits,
    challenge: Challenge,
) -> [Gf128; MASKS] {
    let mut shares = oracle::labels(h0, &labels(sums).0);
    for e in 0..PRODUCTS {
        if apply_form(CHALLENGE_FORMS[e], challenge.bits()) == 1 {
            shares[e] ^= garbled[e];
        }
    }
    combine(sums, &shares)
}

/// The part of a tape that belongs to one mask.
fn residue(tape: &Tape, mask: usize) -> u64 {
    tape.range(WITNESS_BITS + mask * INDEX_BITS, INDEX_BITS)
}

/// The prover's labels L_e, or the verifier's L_e + g_e(Δ)·w.
fn labels(sums: &TapeSums) -> SecretBuffer<WitnessBits> {
    let mut labels = SecretBuffer::filled(Bits::zero(), PRODUCTS);
    for e in 0..PRODUCTS {
        labels.0[e] = label(sums, CHALLENGE_FORMS[e]);
    }
    labels
}

/// The sum of the rows that a public form names.
fn label(sums: &TapeSums, form: u128) -> WitnessBits {
    let mut sum = Bits::zero();
    for row in 0..CHALLENGE_BITS {
        if (form >> row) & 1 == 1 {
            sum.xor_assign(&sums.rows.0[row]);
        }
    }
    witness_part(&sum)
}

/// Applies the gadget's linear map to one party's shares of the residues and products.
fn combine(sums: &TapeSums, products: &ProductBits) -> [Gf128; MASKS] {
    let mut combined = [Gf128::ZERO; MASKS];
    for mask in 0..MASKS {
        combined[mask] = residue_part(sums, mask) + product_part(products, mask);
    }
    combined
}

fn residue_part(sums: &TapeSums, mask: usize) -> Gf128 {
    let mut shares = 0;
    for group in 0..GROUPS {
        shares |= (residue_share(sums, group, mask) as u128) << (group * INDEX_BITS);
    }
    Gf128::subset_sum(&RESIDUE_WEIGHTS, shares)
}

fn product_part(products: &ProductBits, mask: usize) -> Gf128 {
    let mut sum = Gf128::ZERO;
    for e in 0..PRODUCTS {
        sum += Gf128(PRODUCT_WEIGHTS[e]).times_bit((products[e] >> mask) & 1);
    }
    sum
}

/// The prover's Σ j·s_j or the verifier's Σ (Δ_i + j)·s_j, by Horner's rule modulo p_i.
fn residue_share(sums: &TapeSums, group: usize, mask: usize) -> u64 {
    let mut sum = 0;
    for t in 0..INDEX_BITS {
        let row = &sums.rows.0[group * INDEX_BITS + INDEX_BITS - 1 - t];
        sum = (sum << 1) ^ residue(row, mask);
        sum ^= MODULI[group] & secret::mask(sum >> INDEX_BITS);
    }
    sum
}
