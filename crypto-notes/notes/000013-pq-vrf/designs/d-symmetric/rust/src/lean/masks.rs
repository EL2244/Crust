//! Residue masks: tags for random elements of K, at 39 bytes each (design, §2).
//!
//! The trees give shares of `uΔ` modulo their polynomials with nothing sent. The rest of `uΔ` takes
//! the 312 products `f(u)·g(Δ)` of [`super::crt`]. For each of them the verifier has a label
//! `L + g(Δ)·δ`, as in free-XOR garbling, so one bit `Hash(L) + Hash(L + δ) + f(u)` shares the
//! product.

use super::MASKS;
use super::crt::{self, PRODUCTS};
use super::params::{Challenge, Params};
use super::salt::Salt;
use super::vole::Share;
use crate::oracle::{self, Aes128};
use crate::primitives::bits::{bit, combine, combine_vartime, inner_product, mask, truncate};
use crate::primitives::block::Block;
use crate::primitives::field::Gf128;

/// One bit for each mask. One hash of a label serves them all.
pub type MaskBits = u16;

/// The masks. The trees' totals fix their residues, and `coins` give the other 128 − b bits.
pub fn values(params: Params, totals: &[Share], coins: &[Block]) -> [Gf128; MASKS] {
    let lifts = crt::lifts(params);
    let mut masks = [Gf128::ZERO; MASKS];
    for m in 0..MASKS {
        let mut residues = 0;
        for index in 0..params.tree_count() {
            residues |= (totals[index].masks[m] as u128) << params.tree(index).first_bit;
        }
        let quotient = truncate(coins[m].bits(), 128 - params.challenge_bits());
        masks[m] = Gf128::new(combine(&lifts, residues))
            + Gf128::new(crt::modulus(params)) * Gf128::new(quotient);
    }
    masks
}

/// The prover's intercepts, and the garbled bits for each product.
pub fn garble(
    params: Params,
    salt: &Salt,
    rows: &[Share],
    offset: Block,
    masks: &[Gf128; MASKS],
) -> ([Gf128; MASKS], [MaskBits; PRODUCTS]) {
    let (labels, keys) = (labels(params, rows), salt.label_keys(PRODUCTS));
    let (mut shares, mut garbled) = ([0; PRODUCTS], [0; PRODUCTS]);
    for e in 0..PRODUCTS {
        let hash = LabelHash::new(&keys, e);
        let mut forms = 0;
        for m in 0..MASKS {
            forms |= (inner_product(crt::MASK_FORMS[e], masks[m].bits()) as MaskBits) << m;
        }
        shares[e] = hash.of(labels[e]);
        garbled[e] = shares[e] ^ hash.of(labels[e] ^ offset) ^ forms;
    }
    (recombine(params, rows, &shares), garbled)
}

/// The verifier's tags.
pub fn evaluate(
    params: Params,
    salt: &Salt,
    rows: &[Share],
    garbled: &[MaskBits; PRODUCTS],
    challenge: Challenge,
) -> [Gf128; MASKS] {
    let (labels, keys) = (labels(params, rows), salt.label_keys(PRODUCTS));
    let forms = crt::challenge_forms(params);
    let mut shares = [0; PRODUCTS];
    for e in 0..PRODUCTS {
        shares[e] = LabelHash::new(&keys, e).of(labels[e]);
        if inner_product(forms[e], challenge.bits()) {
            shares[e] ^= garbled[e];
        }
    }
    recombine(params, rows, &shares)
}

/// This party's label for each product.
fn labels(params: Params, rows: &[Share]) -> [Block; PRODUCTS] {
    let mut heads = Vec::with_capacity(rows.len());
    for r in 0..rows.len() {
        heads.push(rows[r].witness.0[0]);
    }
    let forms = crt::challenge_forms(params);
    let mut labels = [Block::ZERO; PRODUCTS];
    for e in 0..PRODUCTS {
        labels[e] = Block::new(combine_vartime(&heads, forms[e]));
    }
    labels
}

/// Maps this party's shares of the products and of the trees' residues to shares of each `uΔ`.
fn recombine(params: Params, rows: &[Share], shares: &[MaskBits; PRODUCTS]) -> [Gf128; MASKS] {
    let (weights, tree_weights) = (crt::product_weights(params), crt::tree_weights(params));
    let mut tags = [Gf128::ZERO; MASKS];
    for m in 0..MASKS {
        let mut sum = 0;
        for e in 0..PRODUCTS {
            sum ^= weights[e] & mask(bit(shares[e] as u128, m));
        }
        for index in 0..params.tree_count() {
            let tree = params.tree(index);
            let mut residue = 0;
            for t in 0..tree.depth {
                residue ^= (rows[tree.first_bit + t].masks[m] as u128) << t;
            }
            let start = 2 * tree.first_bit - index;
            sum ^= combine(&tree_weights[start..start + 2 * tree.depth - 1], residue);
        }
        tags[m] = Gf128::new(sum);
    }
    tags
}

/// `Hash(L) = E_0(L) + E_1(L)`, under keys that belong to one product.
struct LabelHash {
    first: Aes128,
    second: Aes128,
}

impl LabelHash {
    fn new(keys: &[Block], product: usize) -> Self {
        Self {
            first: oracle::aes128(keys[2 * product]),
            second: oracle::aes128(keys[2 * product + 1]),
        }
    }

    fn of(&self, label: Block) -> MaskBits {
        let sum = oracle::encrypt128(&self.first, label) ^ oracle::encrypt128(&self.second, label);
        truncate(sum.bits(), MASKS) as MaskBits
    }
}
