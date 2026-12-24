//! A proof's parts and its encoding.

use super::gadget::PRODUCTS;
use super::{BLINDERS, CHECKS, DEGREE, GROUP_BITS, GROUPS, MAX_OPENED_SEEDS};
use crate::Error;
use crate::bits::{self, load_number, take};
use crate::field::Gf128;
use crate::hash::Digest;

/// The two numbers that fix a proof's size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// The length of the witness, which must be a multiple of 8.
    pub witness_bits: usize,
    /// The number of messages in the inner protocol.
    pub pads: usize,
}

impl Shape {
    pub fn proof_bytes(self) -> usize {
        let numbers = CHECKS + self.pads + DEGREE - 1 + MAX_OPENED_SEEDS + 2;
        self.string_bytes() + 16 * numbers + 32 * GROUPS + 4
    }

    /// The bytes that the corrections and the garbled bits take.
    fn string_bytes(self) -> usize {
        self.witness_bits / 8 * GROUPS + self.masks() * (PRODUCTS / 8)
    }

    /// The bits in an item and the number of items, for each encoded field of [`Proof`].
    pub(super) fn layout(self) -> [[usize; 2]; 9] {
        [
            [self.witness_bits, GROUPS],
            [self.masks(), PRODUCTS],
            [128, CHECKS],
            [128, self.pads],
            [128, DEGREE - 1],
            [128, MAX_OPENED_SEEDS],
            [256, GROUPS],
            [128, 2], // The challenge and the salt.
            [32, 1],
        ]
    }

    pub(super) fn masks(self) -> usize {
        BLINDERS + self.pads + CHECKS
    }

    /// Where the pads start among the committed values.
    pub(super) fn first_pad(self) -> usize {
        self.witness_bits + BLINDERS
    }

    /// Where a mask's residue starts in a leaf's tape.
    pub(super) fn tape_offset(self, mask: usize) -> usize {
        self.witness_bits + mask * GROUP_BITS
    }

    pub(super) fn tape_bits(self) -> usize {
        self.tape_offset(self.masks())
    }
}

/// The first message, which follows the statement in the first hash.
pub struct First {
    pub salt: u128,
    pub layout: [[usize; 2]; 9],
    pub commitments: Vec<Digest>,
    pub corrections: Vec<Vec<u64>>,
    pub garbled: Vec<Vec<u64>>,
}

/// A proof. The fields after the shape are encoded in order, little-endian and without gaps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub(super) shape: Shape,
    /// For each group, the witness plus the sum of its tapes.
    pub(super) corrections: Vec<Vec<u64>>,
    /// For each of the gadget's products, one garbled bit for each mask.
    pub(super) garbled: Vec<Vec<u64>>,
    /// The line check's combinations of the committed values.
    pub(super) line_slopes: Vec<Gf128>,
    /// The inner protocol's padded messages.
    pub(super) messages: Vec<Gf128>,
    /// The final polynomial's coefficients of Δ to Δ^8.
    pub(super) coefficients: Vec<Gf128>,
    /// The seeds of the copath, followed by zeros.
    pub(super) seeds: Vec<u128>,
    pub(super) hidden_commitments: Vec<Digest>,
    pub(super) challenge: u128,
    pub(super) salt: u128,
    pub(super) counter: u32,
}

impl Proof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let (len, masks) = (self.shape.witness_bits, self.shape.masks());
        let mut packed = bits::zeros(len * GROUPS + masks * PRODUCTS);
        for i in 0..GROUPS {
            bits::put_all(&mut packed, i * len, &self.corrections[i], len);
        }
        for i in 0..PRODUCTS {
            let start = len * GROUPS + i * masks;
            bits::put_all(&mut packed, start, &self.garbled[i], masks);
        }

        let mut out = Vec::with_capacity(self.shape.proof_bytes());
        bits::write(&mut out, &packed, self.shape.string_bytes());
        write_elements(&mut out, &self.line_slopes);
        write_elements(&mut out, &self.messages);
        write_elements(&mut out, &self.coefficients);
        for i in 0..self.seeds.len() {
            out.extend_from_slice(&self.seeds[i].to_le_bytes());
        }
        for i in 0..self.hidden_commitments.len() {
            out.extend_from_slice(&self.hidden_commitments[i]);
        }
        out.extend_from_slice(&self.challenge.to_le_bytes());
        out.extend_from_slice(&self.salt.to_le_bytes());
        out.extend_from_slice(&self.counter.to_le_bytes());
        out
    }

    pub fn from_bytes(shape: Shape, bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != shape.proof_bytes() {
            return Err(Error::BadLength);
        }
        let (len, masks) = (shape.witness_bits, shape.masks());
        let slopes = shape.string_bytes();
        let messages = slopes + 16 * CHECKS;
        let coefficients = messages + 16 * shape.pads;
        let seeds = coefficients + 16 * (DEGREE - 1);
        let commitments = seeds + 16 * MAX_OPENED_SEEDS;
        let challenge = commitments + 32 * GROUPS;
        Ok(Self {
            shape,
            corrections: read_strings(bytes, 0, len, GROUPS),
            garbled: read_strings(bytes, len * GROUPS, masks, PRODUCTS),
            line_slopes: read_elements(bytes, slopes, CHECKS),
            messages: read_elements(bytes, messages, shape.pads),
            coefficients: read_elements(bytes, coefficients, DEGREE - 1),
            seeds: read_numbers(bytes, seeds, MAX_OPENED_SEEDS),
            hidden_commitments: read_digests(bytes, commitments, GROUPS),
            challenge: load_number(bytes, challenge),
            salt: load_number(bytes, challenge + 16),
            counter: u32::from_le_bytes(take::<4>(bytes, challenge + 32)),
        })
    }
}

fn write_elements(out: &mut Vec<u8>, elements: &[Gf128]) {
    for i in 0..elements.len() {
        out.extend_from_slice(&elements[i].bits().to_le_bytes());
    }
}

/// Strings of `len` bits, from bit `start` on.
fn read_strings(bytes: &[u8], start: usize, len: usize, count: usize) -> Vec<Vec<u64>> {
    let mut strings = Vec::with_capacity(count);
    for i in 0..count {
        strings.push(bits::read(bytes, start + i * len, len));
    }
    strings
}

fn read_elements(bytes: &[u8], start: usize, count: usize) -> Vec<Gf128> {
    let mut elements = Vec::with_capacity(count);
    for i in 0..count {
        elements.push(Gf128::new(load_number(bytes, start + 16 * i)));
    }
    elements
}

fn read_numbers(bytes: &[u8], start: usize, count: usize) -> Vec<u128> {
    let mut numbers = Vec::with_capacity(count);
    for i in 0..count {
        numbers.push(load_number(bytes, start + 16 * i));
    }
    numbers
}

fn read_digests(bytes: &[u8], start: usize, count: usize) -> Vec<Digest> {
    let mut digests = Vec::with_capacity(count);
    for i in 0..count {
        digests.push(take::<32>(bytes, start + 32 * i));
    }
    digests
}
