//! Seed trees whose leaves sum to the offset δ (`proofs.md`, §6).
//!
//! The top two nodes are `a` and `a + δ`. A node `s` with index `j` has the children `T(s)` and
//! `T(s) + s`, where `T(s) = E(s + j) + σ(s)`. So every level sums to δ. Bit `t` of a leaf's index
//! is the turn that its path takes at step `t`.

use super::params::TreeShape;
use super::salt::Salt;
use crate::oracle;
use crate::primitives::block::Block;

/// All the leaves.
pub fn grow(salt: &Salt, shape: TreeShape, top: &[Block; 2]) -> Vec<Block> {
    let mut nodes = vec![Block::ZERO; 1 << shape.depth];
    nodes[0] = top[0];
    nodes[1] = top[1];
    for level in 1..shape.depth {
        split_level(salt, shape, &mut nodes, level);
    }
    nodes
}

/// Appends the siblings of the path to leaf `hidden` from the top down, and returns that leaf.
pub fn open(
    salt: &Salt,
    shape: TreeShape,
    top: &[Block; 2],
    hidden: usize,
    siblings: &mut Vec<Block>,
) -> Block {
    let mut node = top[hidden & 1];
    siblings.push(top[(hidden & 1) ^ 1]);
    for level in 1..shape.depth {
        let cipher = salt.node_cipher(shape, level);
        let index = Block::new((hidden % (1 << level)) as u128);
        let left = oracle::encrypt128(&cipher, node ^ index) ^ orthomorphism(node);
        let children = [left, left ^ node];
        let turn = (hidden >> level) & 1;
        node = children[turn];
        siblings.push(children[turn ^ 1]);
    }
    node
}

/// The leaves, from the siblings that [`open`] gave. The entry at `hidden` is meaningless.
pub fn regrow(salt: &Salt, shape: TreeShape, siblings: &[Block], hidden: usize) -> Vec<Block> {
    let mut nodes = vec![Block::ZERO; 1 << shape.depth];
    nodes[(hidden & 1) ^ 1] = siblings[0];
    for level in 1..shape.depth {
        split_level(salt, shape, &mut nodes, level);
        let on_path = hidden % (2 << level);
        nodes[on_path ^ (1 << level)] = siblings[level];
    }
    nodes
}

/// Replaces the first `2^level` nodes by their left children followed by their right children.
fn split_level(salt: &Salt, shape: TreeShape, nodes: &mut [Block], level: usize) {
    let cipher = salt.node_cipher(shape, level);
    let (parents, rest) = nodes.split_at_mut(1 << level);
    let rights = &mut rest[..parents.len()];
    for j in 0..parents.len() {
        rights[j] = parents[j] ^ Block::new(j as u128);
    }
    oracle::encrypt128_all(&cipher, rights);
    for j in 0..parents.len() {
        let left = rights[j] ^ orthomorphism(parents[j]);
        rights[j] = left ^ parents[j];
        parents[j] = left;
    }
}

/// `σ(low, high) = (low + high, low)`.
#[inline]
fn orthomorphism(x: Block) -> Block {
    x.swap_halves() ^ (x & Block::new(u64::MAX as u128))
}
