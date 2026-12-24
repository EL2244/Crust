use std::{fmt, io};

use crate::{DirectProof, Rotation};

/// Why an operation failed or a proof was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// No value of the requested type has an encoding of this length.
    BadLength,
    /// The proof does not prove the statement.
    InvalidProof,
    /// The two keys of a rotation have the same parity.
    SameParity,
    /// The two keys of a rotation have different sizes.
    MixedKeySizes,
    /// The two lists of a shard differ in length, or that length is not supported.
    BadShard,
    /// A direct proof covers at most [`DirectProof::MAX_LABELS`] inputs.
    TooManyInputs,
    /// No counter gave a usable last challenge. The chance is negligible.
    NoChallenge,
    /// The source of randomness failed.
    Randomness(io::ErrorKind),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadLength => f.write_str("the encoding has the wrong length"),
            Self::InvalidProof => f.write_str("the proof is invalid"),
            Self::SameParity => f.write_str("a rotation needs one odd key and one even key"),
            Self::MixedKeySizes => f.write_str("a rotation needs two keys of the same size"),
            Self::BadShard => write!(
                f,
                "a shard needs equally many old and new labels, a power of two from {} to {}",
                Rotation::MIN_SHARD,
                Rotation::MAX_SHARD,
            ),
            Self::TooManyInputs => write!(
                f,
                "a direct proof covers at most {} inputs",
                DirectProof::MAX_LABELS
            ),
            Self::NoChallenge => f.write_str("no counter gave a usable challenge"),
            Self::Randomness(kind) => write!(f, "could not read random bytes: {kind}"),
        }
    }
}

impl std::error::Error for Error {}
