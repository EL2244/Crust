//! The Fiat–Shamir transcript, and the proof of work that shortens Δ (`proofs.md`, §6, item 5).

use vrf_primitives::aes::PARALLEL_BLOCKS;

use super::degree_check::Polynomial;
use super::line_check::Lines;
use super::params::{Challenge, Params};
use super::proof::store_elements;
use super::salt::Salt;
use super::vole::Digest;
use crate::ascon::DEGREE;
use crate::oracle::{self, Aes256};
use crate::primitives::bits::{load, truncate};
use crate::primitives::block::Block;
use crate::primitives::field::Gf128;

/// A hash of the statement and of the messages so far.
pub struct Transcript([u8; 32]);

impl Transcript {
    /// `sent` is the value, the corrections and the garbled bits.
    pub fn first_message(salt: &Salt, digest: &Digest, sent: &[u8]) -> Self {
        Self(oracle::first_message(&salt.bytes, digest, sent))
    }

    pub fn second_message(self, lines: &Lines) -> Self {
        let mut message = Vec::new();
        store_elements(&mut message, &lines.slopes);
        store_elements(&mut message, &lines.intercepts);
        Self(oracle::second_message(&self.0, &message))
    }

    pub fn third_message(self, params: Params, polynomial: &Polynomial) -> Puzzle {
        let mut message = Vec::new();
        store_elements(&mut message, &polynomial.coefficients);
        store_elements(&mut message, &[polynomial.constant]);
        let hash = oracle::third_message(&self.0, &message);
        Puzzle {
            params,
            hash,
            cipher: oracle::aes256(&hash),
        }
    }

    /// The verifier's random weights in reply to the latest message.
    pub fn weights(&self, count: usize) -> Vec<Gf128> {
        let blocks = oracle::keystream(&oracle::aes256(&self.0), 0, count);
        let mut weights = Vec::with_capacity(count);
        for i in 0..count {
            weights.push(Gf128(blocks[i]));
        }
        weights
    }
}

/// The number of groups of eight counters.
const GROUPS: u32 = 1 << 29;

/// The proof of work on a complete transcript.
///
/// A counter passes with probability `2^(b−128)/d`, and a cheat can answer d of the `2^b`
/// challenges. So each counter is a forgery with probability `2^−128`.
pub struct Puzzle {
    params: Params,
    hash: [u8; 32],
    cipher: Aes256,
}

impl Puzzle {
    /// The challenge that `counter` gives, if it is valid.
    pub fn challenge(&self, counter: u32) -> Option<Challenge> {
        let block = oracle::encrypt256(&self.cipher, Block::new(counter as u128));
        if !self.passes(block) {
            return None;
        }
        let bytes = oracle::challenge(&self.hash, &counter.to_le_bytes());
        let bits = truncate(load(&bytes, 0, 16), self.params.challenge_bits());
        Challenge::new(self.params, bits)
    }

    /// The first valid counter, and its challenge.
    pub fn solve(&self) -> (u32, Challenge) {
        let mut found = None;
        let mut group = 0;
        while found.is_none() && group < GROUPS {
            found = self.solve_in(group * PARALLEL_BLOCKS as u32);
            group += 1;
        }
        found.expect("all counters fail with probability below 2^-1300")
    }

    /// The same among the eight counters from `first`.
    #[inline]
    fn solve_in(&self, first: u32) -> Option<(u32, Challenge)> {
        let blocks = oracle::encrypt256_counters(&self.cipher, first as u128);
        let mut any = false;
        for i in 0..PARALLEL_BLOCKS {
            any |= self.passes(blocks[i]);
        }
        let mut found = None;
        let mut i = 0;
        while any && found.is_none() && i < PARALLEL_BLOCKS as u32 {
            if let Some(challenge) = self.challenge(first + i) {
                found = Some((first + i, challenge));
            }
            i += 1;
        }
        found
    }

    #[inline]
    fn passes(&self, block: Block) -> bool {
        let threshold = (1u64 << (self.params.challenge_bits() - 64)) / DEGREE as u64;
        (block.bits() as u64) < threshold
    }
}

#[cfg(test)]
impl Puzzle {
    /// The challenge that `counter` would give with no proof of work.
    pub(super) fn challenge_without_work(&self, counter: u32) -> Option<Challenge> {
        let bytes = oracle::challenge(&self.hash, &counter.to_le_bytes());
        let bits = truncate(load(&bytes, 0, 16), self.params.challenge_bits());
        Challenge::new(self.params, bits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn puzzle(params: Params, byte: u8) -> Puzzle {
        let hash = [byte; 32];
        let cipher = oracle::aes256(&hash);
        Puzzle {
            params,
            hash,
            cipher,
        }
    }

    #[test]
    fn the_low_half_of_a_block_passes_just_below_the_threshold() {
        for (params, bits) in [
            (Params::Recommended, 48),
            (Params::Fast, 53),
            (Params::Slow, 45),
        ] {
            let threshold = (1u128 << bits) / 9;
            let puzzle = puzzle(params, 0);
            for high in [0, 1 << 64, u128::MAX << 64] {
                assert!(puzzle.passes(Block::new(high)));
                assert!(puzzle.passes(Block::new(high + threshold - 1)));
                assert!(!puzzle.passes(Block::new(high + threshold)));
                assert!(!puzzle.passes(Block::new(high + (1 << 63))));
            }
        }
    }

    #[test]
    fn the_groups_cover_all_counters_once() {
        assert_eq!(GROUPS as u64 * PARALLEL_BLOCKS as u64, 1 << 32);
    }

    #[test]
    fn solve_finds_the_first_valid_counter() {
        for byte in 0..8 {
            let puzzle = puzzle(Params::Fast, byte);
            let (counter, challenge) = puzzle.solve();
            assert!((0..counter).all(|earlier| puzzle.challenge(earlier).is_none()));
            assert_eq!(puzzle.challenge(counter).unwrap().bits(), challenge.bits());
        }
    }

    #[test]
    fn solve_tries_the_first_group() {
        let found = (0u32..).find_map(|n| {
            let mut puzzle = puzzle(Params::Fast, 0);
            puzzle.hash[..4].copy_from_slice(&n.to_le_bytes());
            puzzle.cipher = oracle::aes256(&puzzle.hash);
            let first = (0..8).find(|&counter| puzzle.challenge(counter).is_some())?;
            Some((first, puzzle.solve().0))
        });
        assert!(found.is_some_and(|(first, solved)| first == solved));
    }
}
