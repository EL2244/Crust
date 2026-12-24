use std::fmt;

use crate::{Proof, RING_SIZE};

/// The ways in which an operation can fail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A ring was given this many keys, rather than [`RING_SIZE`].
    RingSize(usize),
    /// The prover's public key is not in the ring.
    NotInRing,
    /// An encoded proof had this many bytes, rather than [`Proof::BYTES`].
    ProofLength(usize),
    /// An encoded proof had nonzero padding, or a challenge that is not allowed.
    MalformedProof,
    /// A well-formed proof does not prove the statement.
    InvalidProof,
    /// None of the 2^32 counters gave a challenge. About one in 5,000 does.
    NoChallenge,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RingSize(n) => write!(f, "a ring has {RING_SIZE} keys, not {n}"),
            Self::NotInRing => write!(f, "the key is not in the ring"),
            Self::ProofLength(n) => write!(f, "a proof has {} bytes, not {n}", Proof::BYTES),
            Self::MalformedProof => write!(f, "the proof is malformed"),
            Self::InvalidProof => write!(f, "the proof does not prove the statement"),
            Self::NoChallenge => write!(f, "no counter gives a challenge"),
        }
    }
}

impl std::error::Error for Error {}
