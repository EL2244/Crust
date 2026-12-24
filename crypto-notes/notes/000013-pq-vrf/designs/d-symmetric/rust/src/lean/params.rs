//! The parameter sets, and how each divides the challenge among its trees.

use crate::primitives::bits::truncate;

/// A trade of proof size against time. These are the three Ascon rows of the design's first table.
///
/// Keys and outputs are the same under all of them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Params {
    /// Nine trees and 112 challenge bits, for proofs of 3,464 bytes.
    #[default]
    Recommended,
    /// Fourteen trees and 117 challenge bits, for proofs of 4,103 bytes.
    Fast,
    /// Seven trees and 109 challenge bits, for proofs of 3,204 bytes.
    Slow,
}

impl Params {
    /// Every parameter set.
    pub const ALL: [Self; 3] = [Self::Recommended, Self::Fast, Self::Slow];

    /// The salt and the prover's coins leave room for this many trees.
    pub(super) const MAX_TREES: usize = 20;

    /// The design's τ.
    pub(super) const fn tree_count(self) -> usize {
        match self {
            Self::Recommended => 9,
            Self::Fast => 14,
            Self::Slow => 7,
        }
    }

    /// The design's b.
    pub(super) const fn challenge_bits(self) -> usize {
        match self {
            Self::Recommended => 112,
            Self::Fast => 117,
            Self::Slow => 109,
        }
    }

    pub(super) const fn challenge_bytes(self) -> usize {
        self.challenge_bits().div_ceil(8)
    }

    /// The length of a leaf's commitment. The soundness proof for AES trees needs two more bytes
    /// at the fast set.
    pub(super) const fn commitment_bytes(self) -> usize {
        match self {
            Self::Recommended | Self::Slow => 17,
            Self::Fast => 19,
        }
    }

    /// A tree. The depths are as equal as possible, with the deeper trees first.
    pub(super) fn tree(self, index: usize) -> TreeShape {
        let (count, bits) = (self.tree_count(), self.challenge_bits());
        let (depth, deeper) = (bits / count, bits % count);
        if index < deeper {
            TreeShape {
                index,
                depth: depth + 1,
                first_bit: index * (depth + 1),
            }
        } else {
            TreeShape {
                index,
                depth,
                first_bit: index * depth + deeper,
            }
        }
    }
}

/// The bits `first_bit..first_bit + depth` of the challenge name this tree's hidden leaf.
#[derive(Clone, Copy)]
pub struct TreeShape {
    pub index: usize,
    pub depth: usize,
    pub first_bit: usize,
}

/// The final challenge, as the indices of the hidden leaves. These are the residues of Δ.
#[derive(Clone, Copy)]
pub struct Challenge(u128);

impl Challenge {
    /// A challenge is a nonzero string of b bits.
    pub fn new(params: Params, bits: u128) -> Option<Self> {
        if bits != 0 && bits >> params.challenge_bits() == 0 {
            Some(Self(bits))
        } else {
            None
        }
    }

    pub fn bits(self) -> u128 {
        self.0
    }

    pub fn hidden_leaf(self, tree: TreeShape) -> usize {
        truncate(self.0 >> tree.first_bit, tree.depth) as usize
    }
}
