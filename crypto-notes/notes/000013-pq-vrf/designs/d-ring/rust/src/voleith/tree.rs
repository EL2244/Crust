//! The seed tree, which commits to all leaves and opens all but one in each group.
//!
//! Node p has the children 2p and 2p + 1. There is no root, since nodes 2 and 3
//! are drawn at random. The groups' leaves are interleaved.

use super::challenge::Challenge;
use crate::backend::{BATCH, Block};
use crate::oracle;
use crate::params::{Digest, GROUPS, INDEX_BITS, Suite};
use crate::primitives::bits::Bits;
use crate::primitives::secret::SecretBuffer;

pub const LEAVES: usize = GROUPS << INDEX_BITS;

/// The whole blocks that hold ℓ bits and a residue for each mask, in words.
pub const TAPE_WORDS: usize = 22;

/// A string r_j as long as the witness, and then a residue s_j for each mask.
pub type Tape = Bits<TAPE_WORDS>;

/// The expansion of a leaf's seed.
#[derive(Clone, Copy)]
pub struct Leaf {
    pub commitment: Digest,
    pub tape: Tape,
}

pub fn leaf_position(group: usize, index: usize) -> usize {
    LEAVES + index * GROUPS + group
}

/// What the verifier learns of the tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub challenge: Challenge,
    /// The seeds of `challenge.opened_nodes()`.
    pub seeds: Vec<Block>,
    pub hidden_commitments: [Digest; GROUPS],
}

pub struct SeedTree {
    suite: Suite,
    h0: Digest,
    nodes: SecretBuffer<Block>,
}

impl SeedTree {
    /// The prover's tree.
    pub fn new(suite: Suite, h0: Digest, top: &[Block; 2]) -> Self {
        Self::grow(suite, h0, &[2, 3], top)
    }

    /// The verifier's tree. The hidden leaves and their ancestors hold junk.
    pub fn from_opening(suite: Suite, h0: Digest, opening: &Opening) -> Self {
        Self::grow(suite, h0, &opening.challenge.opened_nodes(), &opening.seeds)
    }

    /// Expands every node, after replacing those that are given in ascending order.
    fn grow(suite: Suite, h0: Digest, positions: &[usize], seeds: &[Block]) -> Self {
        let mut nodes = SecretBuffer::filled(0, 2 * LEAVES);
        let mut first = 2;
        let mut placed = place(&mut nodes.0, positions, seeds, 0, 2 * first);
        while first < LEAVES {
            // The nodes below `first` have been expanded, so those below twice that exist.
            let count = if first < BATCH { first } else { BATCH };
            expand(suite, &h0, &mut nodes.0, first, count);
            first += count;
            placed = place(&mut nodes.0, positions, seeds, placed, 2 * first);
        }
        Self { suite, h0, nodes }
    }

    /// Expands a batch of a group's leaves, from the index `first` onwards.
    pub fn leaves(&self, group: usize, first: usize) -> [Leaf; BATCH] {
        let (mut positions, mut seeds) = ([0; BATCH], [0; BATCH]);
        for i in 0..BATCH {
            let position = leaf_position(group, first + i);
            positions[i] = position as u64;
            seeds[i] = self.nodes.0[position];
        }
        oracle::leaves(self.suite, &self.h0, &positions, &seeds)
    }

    /// Opens the tree. This consumes it, since two openings reveal the witness.
    pub fn open(self, challenge: Challenge, commitments: &[Digest]) -> Opening {
        let positions = challenge.opened_nodes();
        let mut seeds = Vec::with_capacity(positions.len());
        for i in 0..positions.len() {
            seeds.push(self.nodes.0[positions[i]]);
        }
        let mut hidden_commitments = [[0; 4]; GROUPS];
        for group in 0..GROUPS {
            hidden_commitments[group] =
                commitments[(group << INDEX_BITS) + challenge.hidden_leaf(group)];
        }
        Opening {
            challenge,
            seeds,
            hidden_commitments,
        }
    }
}

/// Puts the given seeds from number `next` on in their places below `end`, and
/// returns the number of the first that is left.
fn place(
    nodes: &mut [Block],
    positions: &[usize],
    seeds: &[Block],
    mut next: usize,
    end: usize,
) -> usize {
    while next < positions.len() && positions[next] < end {
        nodes[positions[next]] = seeds[next];
        next += 1;
    }
    next
}

/// Makes the children of `count` nodes from `first` on.
fn expand(suite: Suite, h0: &Digest, nodes: &mut [Block], first: usize, count: usize) {
    let (mut positions, mut seeds) = ([0; BATCH], [0; BATCH]);
    for i in 0..BATCH {
        positions[i] = (first + i) as u64;
        seeds[i] = nodes[first + i];
    }
    let children = oracle::nodes(suite, h0, &positions, &seeds);
    for i in 0..count {
        nodes[2 * (first + i)] = children[i][0];
        nodes[2 * (first + i) + 1] = children[i][1];
    }
}
