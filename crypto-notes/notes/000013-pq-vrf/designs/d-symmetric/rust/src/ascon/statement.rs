//! What is proved, and the 840 bits that witness it.

use super::commitment::KeyCommitment;
use super::function::Key;
use super::state::{STATE_BYTES, State, load_state, state_bytes};
use crate::oracle;
use crate::primitives::bits::{bit, load, store};
use crate::primitives::block::Block;

/// The value `y = F(k, h)`.
pub type Value = [u8; STATE_BYTES];

/// The claim `(pk, x, y)`: that the key which opens `commitment` maps `input` to `value`.
pub struct Statement<'a> {
    pub commitment: KeyCommitment,
    pub input: &'a [u8],
    pub value: Value,
}

impl<'a> Statement<'a> {
    pub fn evaluate(commitment: KeyCommitment, input: &'a [u8], key: Key) -> Self {
        let value = state_bytes(&key.evaluate(&input_point(&commitment, input)));
        Self {
            commitment,
            input,
            value,
        }
    }

    /// The lifted key, and the state after round 6 of each of the two calls to the permutation.
    ///
    /// The string starts with `k1` and `k2`, because the first 128 bits are the trees' offset and must
    /// be unguessable. It ends with `k3`, of which only eight bits are committed.
    pub fn witness(&self, key: Key) -> WitnessBits {
        let k = key.lifted();
        let v = key
            .middle_state(&input_point(&self.commitment, self.input))
            .0;
        let c = key.middle_state(&self.commitment.point()).0;
        WitnessBits([
            join(k[0], k[1]),
            join(k[2], v[0]),
            join(v[1], v[2]),
            join(v[3], v[4]),
            join(c[0], c[1]),
            join(c[2], c[3]),
            join(c[4], k[3]),
        ])
    }
}

fn join(low: u64, high: u64) -> u128 {
    low as u128 | (high as u128) << 64
}

/// `h = H(pk, x)`.
pub fn input_point(commitment: &KeyCommitment, input: &[u8]) -> State<u64> {
    load_state(&oracle::input_point(&commitment.0, input), 0)
}

/// A witness, or a share of one, as the flat string that the proof system sees.
#[derive(Clone, Copy)]
pub struct WitnessBits(pub [u128; Self::WORDS]);

impl WitnessBits {
    /// The design's ℓ.
    pub const LEN: usize = 840;
    pub const WORDS: usize = Self::LEN.div_ceil(128);
    pub const TAIL_BYTES: usize = Self::LEN / 8 - Block::BYTES;

    pub const ZERO: Self = Self([0; Self::WORDS]);

    /// Zero in the first 128 bits, and then the string whose encoding starts at place `at`.
    pub fn load_tail(bytes: &[u8], at: usize) -> Self {
        let mut words = [0; Self::WORDS];
        for i in 1..Self::WORDS - 1 {
            words[i] = load(bytes, at + 16 * (i - 1), 16);
        }
        words[Self::WORDS - 1] = load(bytes, at + 80, 9);
        Self(words)
    }

    /// Appends the encoding of all but the first 128 bits.
    pub fn store_tail(&self, bytes: &mut Vec<u8>) {
        for i in 1..Self::WORDS - 1 {
            store(bytes, self.0[i], 16);
        }
        store(bytes, self.0[Self::WORDS - 1], 9);
    }

    /// The first 128 bits.
    pub fn head(&self) -> Block {
        Block::new(self.0[0])
    }

    pub fn bit(&self, index: usize) -> bool {
        bit(self.0[index / 128], index % 128)
    }

    #[inline]
    pub fn add(&mut self, other: &Self) {
        for i in 0..Self::WORDS {
            self.0[i] ^= other.0[i];
        }
    }
}
