//! The proof and its encoding, which is that of `lean.c`.

use super::crt::PRODUCTS;
use super::masks::MaskBits;
use super::params::{Challenge, Params};
use super::{LINES, MASKS};
use crate::Error;
use crate::ascon::{DEGREE, Value, WitnessBits};
use crate::primitives::bits::{load, store};
use crate::primitives::block::Block;
use crate::primitives::field::Gf128;

const VALUE_BYTES: usize = 40;
const GARBLED_BYTES: usize = PRODUCTS * MASKS / 8;
const COUNTER_BYTES: usize = 4;

/// A value of the keyed function, with the argument that it is right.
///
/// The encoding has these fields in order, at the sizes of [`Params::Recommended`].
///
/// | Field                                 | Bytes    |
/// |---------------------------------------|----------|
/// | The value `y`                         | 40       |
/// | A correction for each tree            | 9 × 89   |
/// | The garbled bits of the masks         | 12 × 39  |
/// | The slopes of the line check          | 4 × 16   |
/// | The coefficients of the degree check  | 8 × 16   |
/// | The opened seeds                      | 112 × 16 |
/// | The commitments of the hidden leaves  | 9 × 17   |
/// | The challenge                         | 14       |
/// | The counter of the proof of work      | 4        |
///
/// The output is unique but the proof is not, since the key's owner could make others.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub(super) params: Params,
    /// The encoding. Its length is right, and its challenge is in range.
    pub(super) bytes: Vec<u8>,
}

/// Where each field of the encoding starts.
struct Layout {
    garbled: usize,
    slopes: usize,
    coefficients: usize,
    seeds: usize,
    commitments: usize,
    challenge: usize,
    counter: usize,
}

impl Layout {
    const fn new(params: Params) -> Self {
        let garbled = VALUE_BYTES + params.tree_count() * WitnessBits::TAIL_BYTES;
        let slopes = garbled + GARBLED_BYTES;
        let coefficients = slopes + LINES * Block::BYTES;
        let seeds = coefficients + (DEGREE - 1) * Block::BYTES;
        let commitments = seeds + params.challenge_bits() * Block::BYTES;
        let challenge = commitments + params.tree_count() * params.commitment_bytes();
        Self {
            garbled,
            slopes,
            coefficients,
            seeds,
            commitments,
            challenge,
            counter: challenge + params.challenge_bytes(),
        }
    }
}

impl Proof {
    /// The length of every proof at these parameters.
    pub const fn encoded_len(params: Params) -> usize {
        Layout::new(params).counter + COUNTER_BYTES
    }

    /// Encodes the proof. The parameters are not included.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.bytes.clone()
    }

    /// Decodes a proof, without verifying it.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Length`] or [`Error::MalformedChallenge`] if `bytes` encodes no proof at
    /// these parameters.
    pub fn from_bytes(params: Params, bytes: &[u8]) -> Result<Self, Error> {
        let (expected, actual) = (Self::encoded_len(params), bytes.len());
        if actual != expected {
            return Err(Error::Length { expected, actual });
        }
        let bytes = bytes.to_vec();
        let proof = Self { params, bytes };
        match proof.challenge() {
            Some(_) => Ok(proof),
            None => Err(Error::MalformedChallenge),
        }
    }

    pub(crate) fn value(&self) -> Value {
        let mut value = [0; VALUE_BYTES];
        value.copy_from_slice(&self.bytes[..VALUE_BYTES]);
        value
    }

    /// The value, the corrections and the garbled bits.
    pub(super) fn first_message(&self) -> &[u8] {
        &self.bytes[..Layout::new(self.params).slopes]
    }

    /// The witness plus a tree's total. Its first 128 bits are zero, and are not sent.
    pub(super) fn correction(&self, tree: usize) -> WitnessBits {
        WitnessBits::load_tail(&self.bytes, VALUE_BYTES + tree * WitnessBits::TAIL_BYTES)
    }

    /// The twelve bits of each of two products are packed into three bytes.
    pub(super) fn garbled(&self) -> [MaskBits; PRODUCTS] {
        let start = Layout::new(self.params).garbled;
        let mut garbled = [0; PRODUCTS];
        for pair in 0..PRODUCTS / 2 {
            let bits = load(&self.bytes, start + 3 * pair, 3);
            garbled[2 * pair] = (bits % (1 << MASKS)) as MaskBits;
            garbled[2 * pair + 1] = (bits >> MASKS) as MaskBits;
        }
        garbled
    }

    pub(super) fn slopes(&self) -> [Gf128; LINES] {
        self.elements(Layout::new(self.params).slopes)
    }

    pub(super) fn coefficients(&self) -> [Gf128; DEGREE - 1] {
        self.elements(Layout::new(self.params).coefficients)
    }

    /// The opened seed for one bit of the challenge.
    pub(super) fn seed(&self, bit: usize) -> Block {
        let start = Layout::new(self.params).seeds;
        Block::load(&self.bytes, start + bit * Block::BYTES, Block::BYTES)
    }

    /// The commitment of a tree's hidden leaf, padded with zeros.
    pub(super) fn commitment(&self, tree: usize) -> [Block; 2] {
        let len = self.params.commitment_bytes();
        let start = Layout::new(self.params).commitments + tree * len;
        [
            Block::load(&self.bytes, start, Block::BYTES),
            Block::load(&self.bytes, start + Block::BYTES, len - Block::BYTES),
        ]
    }

    pub(super) fn challenge(&self) -> Option<Challenge> {
        let start = Layout::new(self.params).challenge;
        let bits = load(&self.bytes, start, self.params.challenge_bytes());
        Challenge::new(self.params, bits)
    }

    pub(super) fn counter(&self) -> u32 {
        load(&self.bytes, Layout::new(self.params).counter, COUNTER_BYTES) as u32
    }

    fn elements<const N: usize>(&self, start: usize) -> [Gf128; N] {
        let mut elements = [Gf128::ZERO; N];
        for i in 0..N {
            elements[i] = Gf128::new(load(&self.bytes, start + i * Block::BYTES, Block::BYTES));
        }
        elements
    }
}

pub fn store_elements(bytes: &mut Vec<u8>, elements: &[Gf128]) {
    for i in 0..elements.len() {
        store(bytes, elements[i].bits(), Block::BYTES);
    }
}

pub fn store_garbled(bytes: &mut Vec<u8>, garbled: &[MaskBits; PRODUCTS]) {
    for pair in 0..PRODUCTS / 2 {
        let (low, high) = (garbled[2 * pair] as u128, garbled[2 * pair + 1] as u128);
        store(bytes, low | high << MASKS, 3);
    }
}
