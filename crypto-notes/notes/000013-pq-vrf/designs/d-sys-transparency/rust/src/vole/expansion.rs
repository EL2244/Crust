//! From the leaves of the seed tree to the tags of the committed values.
//!
//! A leaf expands to a commitment and a *tape*. The tape has one bit for each witness bit, and then
//! one residue of 11 bits for each mask.

use super::gadget;
use super::tree::{hidden_index, leaf_node};
use super::{DELTA_BITS, GROUP_BITS, GROUP_SIZE, GROUPS, Shape};
use crate::bits::{self, Bit};
use crate::field::Gf128;
use crate::hash::{self, Digest};

/// What either party derives from the leaves that it knows.
pub struct Expansion {
    shape: Shape,
    /// The leaves' commitments, group by group.
    pub commitments: Vec<Digest>,
    /// For each group, the sum of its tapes.
    totals: Vec<Vec<u64>>,
    /// For each group and each bit of the index, the sum of the tapes whose index has that bit.
    rows: Vec<Vec<u64>>,
}

/// A leaf's commitment and tape, or zeros if the leaf is unknown.
fn expand(salt: u128, tree: &[Option<u128>], node: usize, len: usize) -> (Digest, Vec<u64>) {
    let known = tree[node];
    match known {
        Some(seed) => hash::leaf(salt, node, seed, bits::words(len)),
        None => ([0; 32], bits::zeros(len)),
    }
}

impl Expansion {
    /// Each group is numbered from the leaf that `origin` hides, which then appears in no row. The
    /// prover takes 0.
    pub fn new(shape: Shape, salt: u128, tree: &[Option<u128>], origin: u128) -> Self {
        let mut expansion = Self {
            shape,
            commitments: vec![[0; 32]; GROUPS * GROUP_SIZE],
            totals: Vec::with_capacity(GROUPS),
            rows: Vec::with_capacity(DELTA_BITS),
        };
        for group in 0..GROUPS {
            let tapes = expansion.tapes(salt, tree, group, hidden_index(origin, group));
            expansion.add_group(tapes);
        }
        expansion
    }

    /// Hashes a group's leaves.
    fn tapes(
        &mut self,
        salt: u128,
        tree: &[Option<u128>],
        group: usize,
        origin: usize,
    ) -> Vec<Vec<u64>> {
        let len = self.shape.tape_bits();
        let mut tapes = Vec::with_capacity(GROUP_SIZE);
        for position in 0..GROUP_SIZE {
            let index = position ^ origin;
            let (commitment, tape) = expand(salt, tree, leaf_node(group, index), len);
            self.commitments[group * GROUP_SIZE + index] = commitment;
            tapes.push(tape);
        }
        tapes
    }

    /// Adds neighbours level by level. The odd entries of a level add up to its row.
    fn add_group(&mut self, mut tapes: Vec<Vec<u64>>) {
        for _ in 0..GROUP_BITS {
            let mut row = bits::zeros(self.shape.tape_bits());
            let mut sums = Vec::with_capacity(tapes.len() / 2);
            for i in 0..tapes.len() / 2 {
                let mut sum = tapes[2 * i].clone();
                bits::add(&mut sum, &tapes[2 * i + 1]);
                bits::add(&mut row, &tapes[2 * i + 1]);
                sums.push(sum);
            }
            self.rows.push(row);
            tapes = sums;
        }
        self.totals.push(tapes[0].clone());
    }

    /// For the verifier. After this, a row is the prover's plus the witness times one bit of the
    /// challenge.
    pub fn correct(&mut self, challenge: u128, hidden: &[Digest], corrections: &[Vec<u64>]) {
        for group in 0..GROUPS {
            let index = hidden_index(challenge, group);
            self.commitments[group * GROUP_SIZE + index] = hidden[group];
        }
        for i in 0..DELTA_BITS {
            if Bit::of_number(challenge, i).is_set() {
                bits::add(&mut self.rows[i], &corrections[i / GROUP_BITS]);
            }
        }
    }

    /// For the prover, the difference between the witness and each group's sum.
    pub fn corrections(&self, witness: &[u64]) -> Vec<Vec<u64>> {
        let mut corrections = Vec::with_capacity(GROUPS);
        for group in 0..GROUPS {
            let mut correction = bits::cut(&self.totals[group], self.shape.witness_bits);
            bits::add(&mut correction, witness);
            corrections.push(correction);
        }
        corrections
    }

    /// For the prover, a mask. Its residues are the groups' sums.
    pub fn mask(&self, index: usize, coins: u128) -> Gf128 {
        let offset = self.shape.tape_offset(index);
        let mut mask = gadget::spare(coins);
        for i in 0..DELTA_BITS {
            let bit = Bit::of(&self.totals[i / GROUP_BITS], offset + i % GROUP_BITS);
            mask = mask.add(gadget::lift_column(i).select(bit));
        }
        mask
    }

    /// The garbling label of a form g: L for the prover, and L + g(Δ)·w for the verifier.
    pub fn label(&self, form: u128) -> Vec<u64> {
        let len = self.shape.witness_bits;
        let mut sum = bits::zeros(len);
        for i in 0..DELTA_BITS {
            if Bit::of_number(form, i).is_set() {
                bits::add(&mut sum, &self.rows[i][..bits::words(len)]);
            }
        }
        bits::cut(&sum, len)
    }

    /// The tag of each committed value x: v for the prover, and xΔ + v for the verifier.
    ///
    /// `shares` holds this party's share of each product `f(u)·g(Δ)`, with one bit for each mask u.
    pub fn tags(&self, shares: &[Vec<u64>]) -> Vec<Gf128> {
        let mut tags = Vec::new();
        for i in 0..self.shape.witness_bits {
            tags.push(self.witness_tag(i));
        }
        for index in 0..self.shape.masks() {
            tags.push(self.mask_tag(shares, index));
        }
        tags
    }

    fn witness_tag(&self, index: usize) -> Gf128 {
        let mut tag = Gf128::zero();
        for i in 0..DELTA_BITS {
            let bit = Bit::of(&self.rows[i], index);
            tag = tag.add(gadget::lift_column(i).select(bit));
        }
        tag
    }

    fn mask_tag(&self, shares: &[Vec<u64>], index: usize) -> Gf128 {
        let offset = self.shape.tape_offset(index);
        let mut tag = Gf128::zero();
        for i in 0..DELTA_BITS {
            for j in 0..GROUP_BITS {
                let bit = Bit::of(&self.rows[i], offset + j);
                tag = tag.add(gadget::residue_weight(i, j).select(bit));
            }
        }
        for product in 0..gadget::PRODUCTS {
            let bit = Bit::of(&shares[product], index);
            tag = tag.add(gadget::product_weight(product).select(bit));
        }
        tag
    }
}
