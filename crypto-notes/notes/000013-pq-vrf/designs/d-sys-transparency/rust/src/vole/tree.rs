//! FAEST's single seed tree, hashed with SHAKE.
//!
//! Node 1 is the root, and node p has children 2p and 2p + 1. The leaves are dealt in turn to the
//! groups. An opening reveals all but one leaf of each group.

use super::{GROUP_BITS, GROUP_SIZE, GROUPS};
use crate::hash;

/// 11 groups of 2^11.
const LEAVES: usize = 22528;

pub fn leaf_node(group: usize, index: usize) -> usize {
    LEAVES + index * GROUPS + group
}

/// The leaf of a group that the last challenge hides. Its first 121 bits name these leaves, and
/// are the residues of Δ.
pub fn hidden_index(challenge: u128, group: usize) -> usize {
    ((challenge >> (group * GROUP_BITS)) % GROUP_SIZE as u128) as usize
}

/// The nodes whose seeds give all other leaves, in ascending order.
pub fn copath(challenge: u128) -> Vec<usize> {
    let mut on_path = vec![false; 2 * LEAVES];
    for group in 0..GROUPS {
        let mut node = leaf_node(group, hidden_index(challenge, group));
        while node > 0 {
            on_path[node] = true;
            node /= 2;
        }
    }
    let mut nodes = Vec::new();
    for node in 2..2 * LEAVES {
        if on_path[node / 2] && !on_path[node] {
            nodes.push(node);
        }
    }
    nodes
}

/// The seeds that one party knows: those of the given nodes, and all below them.
pub fn grow(salt: u128, nodes: &[usize], seeds: &[u128]) -> Vec<Option<u128>> {
    let mut tree = vec![None; 2 * LEAVES];
    for i in 0..nodes.len() {
        tree[nodes[i]] = Some(seeds[i]);
    }
    for node in 1..LEAVES {
        if let Some(seed) = tree[node] {
            let children = hash::tree(salt, node, seed);
            tree[2 * node] = Some(children[0]);
            tree[2 * node + 1] = Some(children[1]);
        }
    }
    tree
}
