use std::fmt;

/// The reason that a key or a proof was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// An encoding has the wrong number of bytes.
    Length {
        /// The required length.
        expected: usize,
        /// The length that was given.
        actual: usize,
    },
    /// The challenge in a proof is zero, or one of its padding bits is set.
    MalformedChallenge,
    /// A well-formed proof does not hold for this key and input.
    InvalidProof,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Length { expected, actual } => {
                write!(f, "expected {expected} bytes, got {actual}")
            }
            Self::MalformedChallenge => f.write_str("the proof's challenge is out of range"),
            Self::InvalidProof => f.write_str("the proof does not verify"),
        }
    }
}

impl std::error::Error for Error {}
