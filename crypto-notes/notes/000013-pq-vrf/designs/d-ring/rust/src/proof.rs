//! Statements, proofs and the proof's encoding.

use crate::backend::Block;
use crate::circuit::WitnessBits;
use crate::params::*;
use crate::primitives::bits::{self, Bits};
use crate::primitives::field::Gf128;
use crate::voleith::{self, challenge::Challenge, masks::ProductBits, tree::Opening};
use crate::{Error, Output, Ring, oracle};

/// What the prover and the verifier must agree on.
#[derive(Clone, Copy, Debug)]
pub struct Statement<'a> {
    /// The generator inside the proof.
    pub suite: Suite,
    /// The keys among which the prover hides.
    pub ring: &'a Ring,
    /// The VRF's input x, which is the nullifier's scope.
    pub input: &'a [u8],
    /// A message that the proof signs. It does not affect the output.
    pub message: &'a [u8],
}

/// The value v, with an argument that one key gives both v and a member of the ring.
///
/// Each proof has exactly one encoding, in which all padding is zero.
///
/// | Bytes | Part                                    |
/// |------:|-----------------------------------------|
/// |    40 | the value v                             |
/// |    16 | the salt                                |
/// | 1,644 | 11 corrections of 1,195 bits, padded    |
/// |   468 | 312 garbled products for 12 masks       |
/// |    64 | α                                       |
/// |   128 | the polynomial A, without its constant  |
/// | 1,696 | up to 106 seeds, padded                 |
/// |   352 | the commitments of the 11 hidden leaves |
/// |    16 | the challenge                           |
/// |     4 | the grinding counter                    |
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub(crate) value: Lanes,
    pub(crate) salt: Block,
    pub(crate) first_message: FirstMessage,
    pub(crate) alpha: [Gf128; LINE_CHECKS],
    /// The coefficients of A, from that of Δ^(d − 1) down to that of Δ.
    pub(crate) polynomial: [Gf128; DEGREE - 1],
    pub(crate) opening: Opening,
    pub(crate) counter: u32,
}

impl Proof {
    /// The length of the encoding, which is 4,428.
    pub const BYTES: usize = 4428;

    /// Checks the proof, and returns the prover's output on the statement's input.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidProof`] unless it proves this statement.
    pub fn verify(&self, statement: &Statement<'_>) -> Result<Output, Error> {
        if !voleith::verify(statement, self) {
            return Err(Error::InvalidProof);
        }
        Ok(Output(oracle::output(statement.input, &self.value)))
    }

    /// Encodes the proof.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        bits::write_words(&mut bytes, 0, &self.value);
        bits::write_block(&mut bytes, SALT, self.salt);
        self.first_message.write(&mut bytes, FIRST_MESSAGE);
        write_elements(&mut bytes, ALPHA, &self.alpha);
        write_elements(&mut bytes, POLYNOMIAL, &self.polynomial);
        self.opening.write(&mut bytes);
        bits::write(&mut bytes, COUNTER, 32, self.counter as u64);
        bytes
    }

    /// Decodes a proof, without verifying it.
    ///
    /// # Errors
    ///
    /// Fails if the length is wrong, any padding is nonzero, or the challenge is
    /// zero or needs too many seeds.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != Self::BYTES {
            return Err(Error::ProofLength(bytes.len()));
        }
        let first_message = FirstMessage::read(bytes, FIRST_MESSAGE)?;
        let opening = Opening::read(bytes)?;
        Ok(Self {
            value: bits::read_words(bytes, 0),
            salt: bits::read_block(bytes, SALT),
            first_message,
            alpha: read_elements(bytes, ALPHA),
            polynomial: read_elements(bytes, POLYNOMIAL),
            opening,
            counter: bits::read(bytes, COUNTER, 32) as u32,
        })
    }
}

// The bits at which the parts begin.
const SALT: usize = 8 * 40;
const FIRST_MESSAGE: usize = 8 * 56;
const ALPHA: usize = 8 * 2168;
const POLYNOMIAL: usize = 8 * 2232;
const SEEDS: usize = 8 * 2360;
const COMMITMENTS: usize = 8 * 4056;
const CHALLENGE: usize = 8 * 4408;
const COUNTER: usize = 8 * 4424;

/// The bit of the first message at which the garbled products begin.
const GARBLED: usize = 8 * 1644;

/// The length of the encoding of a [`FirstMessage`].
pub const FIRST_MESSAGE_BYTES: usize = 2112;

/// The part of the first message that is sent, rather than recomputed from the tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FirstMessage {
    pub corrections: [WitnessBits; GROUPS],
    pub garbled: ProductBits,
}

impl FirstMessage {
    pub fn to_bytes(&self) -> [u8; FIRST_MESSAGE_BYTES] {
        let mut bytes = [0; FIRST_MESSAGE_BYTES];
        self.write(&mut bytes, 0);
        bytes
    }

    fn write(&self, bytes: &mut [u8], start: usize) {
        for group in 0..GROUPS {
            write_correction(
                bytes,
                start + group * WITNESS_BITS,
                &self.corrections[group],
            );
        }
        for e in 0..PRODUCTS {
            bits::write(bytes, start + GARBLED + e * MASKS, MASKS, self.garbled[e]);
        }
    }

    fn read(bytes: &[u8], start: usize) -> Result<Self, Error> {
        let end = GROUPS * WITNESS_BITS;
        if bits::read(bytes, start + end, GARBLED - end) != 0 {
            return Err(Error::MalformedProof);
        }
        let mut corrections = [Bits::zero(); GROUPS];
        for group in 0..GROUPS {
            corrections[group] = read_correction(bytes, start + group * WITNESS_BITS);
        }
        let mut garbled = [0; PRODUCTS];
        for e in 0..PRODUCTS {
            garbled[e] = bits::read(bytes, start + GARBLED + e * MASKS, MASKS);
        }
        Ok(Self {
            corrections,
            garbled,
        })
    }
}

fn write_correction(bytes: &mut [u8], start: usize, correction: &WitnessBits) {
    for i in 0..WITNESS_BITS {
        bits::write(bytes, start + i, 1, correction.get(i));
    }
}

fn read_correction(bytes: &[u8], start: usize) -> WitnessBits {
    let mut correction = Bits::zero();
    for i in 0..WITNESS_BITS {
        correction.put(i, 1, bits::read(bytes, start + i, 1));
    }
    correction
}

impl Opening {
    fn write(&self, bytes: &mut [u8]) {
        for i in 0..self.seeds.len() {
            bits::write_block(bytes, SEEDS + 128 * i, self.seeds[i]);
        }
        for group in 0..GROUPS {
            let commitment = &self.hidden_commitments[group];
            bits::write_words(bytes, COMMITMENTS + 256 * group, commitment);
        }
        bits::write_block(bytes, CHALLENGE, self.challenge.bits());
    }

    fn read(bytes: &[u8]) -> Result<Self, Error> {
        let Some(challenge) = Challenge::new(bits::read_block(bytes, CHALLENGE)) else {
            return Err(Error::MalformedProof);
        };
        let used = challenge.opened_nodes().len();
        let mut unused = 0;
        for i in used..MAX_OPENED_SEEDS {
            unused |= bits::read_block(bytes, SEEDS + 128 * i);
        }
        if unused != 0 {
            return Err(Error::MalformedProof);
        }
        let mut seeds = Vec::with_capacity(used);
        for i in 0..used {
            seeds.push(bits::read_block(bytes, SEEDS + 128 * i));
        }
        let mut hidden_commitments = [[0; 4]; GROUPS];
        for group in 0..GROUPS {
            hidden_commitments[group] = bits::read_words(bytes, COMMITMENTS + 256 * group);
        }
        Ok(Self {
            challenge,
            seeds,
            hidden_commitments,
        })
    }
}

fn write_elements(bytes: &mut [u8], start: usize, elements: &[Gf128]) {
    for i in 0..elements.len() {
        bits::write_block(bytes, start + 128 * i, elements[i].0);
    }
}

fn read_elements<const N: usize>(bytes: &[u8], start: usize) -> [Gf128; N] {
    let mut elements = [Gf128::ZERO; N];
    for i in 0..N {
        elements[i] = Gf128(bits::read_block(bytes, start + 128 * i));
    }
    elements
}
