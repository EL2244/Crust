//! The last challenge Δ, which names the hidden leaf of each group.

use super::gadget::LIFT;
use super::tree::{LEAVES, leaf_position};
use crate::backend::BATCH;
use crate::oracle;
use crate::params::{CHALLENGE_BITS, Digest, GRINDING_BITS, GROUPS, INDEX_BITS, MAX_OPENED_SEEDS};
use crate::primitives::field::Gf128;

/// An allowed challenge. Its low b bits are the hidden leaves' indices, which
/// are also the residues of Δ. The other seven are only compared with the hash.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Challenge(u128);

impl Challenge {
    /// Refuses Δ = 0, and any challenge that needs more than T seeds.
    pub fn new(bits: u128) -> Option<Self> {
        let challenge = Self(bits);
        if bits % (1 << CHALLENGE_BITS) == 0 {
            return None;
        }
        if challenge.opened_nodes().len() > MAX_OPENED_SEEDS {
            return None;
        }
        Some(challenge)
    }

    /// Finds the first counter that gives a challenge.
    pub fn grind(h3: &Digest) -> Option<(u32, Self)> {
        let mut first = 0;
        while first < 1 << 32 {
            if let Some(found) = Self::search(h3, first) {
                return Some(found);
            }
            first += BATCH as u64;
        }
        None
    }

    /// Finds the first such counter in a batch.
    fn search(h3: &Digest, first: u64) -> Option<(u32, Self)> {
        let (bits, work) = oracle::grinding(h3, first);
        for i in 0..BATCH {
            if let Some(challenge) = Self::with_work(bits[i], work[i]) {
                return Some(((first + i as u64) as u32, challenge));
            }
        }
        None
    }

    fn with_work(bits: u128, work: u64) -> Option<Self> {
        if work % (1 << GRINDING_BITS) != 0 {
            return None;
        }
        Self::new(bits)
    }

    /// Whether the counter gives this challenge.
    pub fn follows(self, h3: &Digest, counter: u32) -> bool {
        let (bits, work) = oracle::grinding(h3, counter as u64);
        work[0] % (1 << GRINDING_BITS) == 0 && bits[0] == self.0
    }

    pub fn bits(self) -> u128 {
        self.0
    }

    /// Δ as an element of K.
    pub fn delta(self) -> Gf128 {
        Gf128::subset_sum(&LIFT, self.0)
    }

    /// Δ_i, the index of the leaf that stays hidden in a group.
    pub fn hidden_leaf(self, group: usize) -> usize {
        ((self.0 >> (group * INDEX_BITS)) % (1 << INDEX_BITS)) as usize
    }

    /// The positions, in order, of the nodes that cover all other leaves.
    pub fn opened_nodes(self) -> Vec<usize> {
        let mut hidden = vec![false; 2 * LEAVES];
        for group in 0..GROUPS {
            mark_path(&mut hidden, leaf_position(group, self.hidden_leaf(group)));
        }
        let mut nodes = Vec::new();
        for parent in 1..LEAVES {
            if hidden[parent] {
                if !hidden[2 * parent] {
                    nodes.push(2 * parent);
                }
                if !hidden[2 * parent + 1] {
                    nodes.push(2 * parent + 1);
                }
            }
        }
        nodes
    }
}

/// Marks a node and all its ancestors, up to the place of a root.
fn mark_path(hidden: &mut [bool], mut node: usize) {
    while node > 0 {
        hidden[node] = true;
        node /= 2;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_is_refused_whatever_the_spare_bits() {
        assert_eq!(Challenge::new(0), None);
        assert_eq!(Challenge::new(1 << CHALLENGE_BITS), None);
        assert!(Challenge::new(1 | 1 << CHALLENGE_BITS).is_some());
    }

    #[test]
    fn all_nine_bits_of_work_are_needed() {
        let h3 = [1, 2, 3, 4];
        let mut seen = 0;
        for counter in 0..1 << 14 {
            let (bits, work) = oracle::grinding(&h3, counter as u64);
            let work = work[0] % (1 << GRINDING_BITS);
            assert_eq!(Challenge(bits[0]).follows(&h3, counter), work == 0);
            assert!(!Challenge(bits[0] ^ 1 << 127).follows(&h3, counter));
            seen |= if work.is_power_of_two() { work } else { 0 };
        }
        assert_eq!(seen, 0x1ff);
        for bit in 0..9 {
            assert_eq!(Challenge::with_work(1, 1 << bit), None);
        }
        assert!(Challenge::with_work(1, 1 << 9).is_some());
    }

    #[test]
    fn grinding_gives_the_first_counter_and_every_bit_is_compared() {
        for seed in 0..16 {
            let h3 = [seed, 0, 0, 0];
            let (counter, challenge) = Challenge::grind(&h3).unwrap();
            let passes = |counter| {
                let (bits, work) = oracle::grinding(&h3, counter);
                Challenge::with_work(bits[0], work[0])
            };
            assert_eq!((0..).find_map(passes), Some(challenge));
            assert!(challenge.follows(&h3, counter));
            for bit in 0..128 {
                assert!(!Challenge(challenge.0 ^ 1 << bit).follows(&h3, counter));
            }
        }
    }

    #[test]
    fn grinding_tries_counter_zero() {
        let passes = |h3: &Digest| {
            let (bits, work) = oracle::grinding(h3, 0);
            Challenge::with_work(bits[0], work[0]).is_some()
        };
        let h3 = (0..).map(|seed| [seed, 0, 0, 0]).find(passes).unwrap();
        assert_eq!(Challenge::grind(&h3).unwrap().0, 0);
    }
}
