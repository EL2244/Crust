//! Errors, and the choices that a caller makes locally.
#![forbid(unsafe_code)]
use crate::sys;
use core::fmt;

/// Why a call failed. A ciphertext that is rejected is not an error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A hedging key of 48 equal bytes.
    Hedge,
    /// The source of randomness failed.
    Entropy,
    /// Memory could not be allocated, or could not be locked (see [`Memory`]).
    Memory,
    /// A key or ciphertext has the wrong length.
    Length,
    /// A key fails one of its checks.
    Malformed,
    /// None of 100 candidates passed the overlap test.
    Sampler,
    /// The row generator gave a wrong answer in its test before first use.
    SelfTest,
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "ShannonKEM: {self:?}")
    }
}
impl std::error::Error for Error {}

/// What to do when secret memory cannot be locked in RAM, kept out of core dumps and cleared in forked children.
/// A forked child keeps hedges and keys, but not their locks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Memory {
    /// Fail with [`Error::Memory`].
    #[default]
    Locked,
    /// Go on. Memory is still wiped after use.
    BestEffort,
}
/// Working memory, up to 32 MiB, stays locked (and wiped) from one call to the next. This gives back what is not in use.
pub fn release_memory() {
    sys::release()
}
/// An instruction set. All give the same bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Backend {
    /// Code for any little-endian target.
    Portable,
    /// AVX2.
    Avx2,
    /// AVX-512 (F, BW, DQ, VL).
    #[default]
    Avx512,
}
impl Backend {
    /// The backend that runs on this processor when `self` is the limit.
    pub fn resolve(self) -> Backend {
        sys::best(self)
    }
}
/// Local choices; the peer need not share them.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// See [`Memory`].
    pub memory: Memory,
    /// The highest backend to use.
    pub backend: Backend,
    /// Threads to use within a call, at most 64 and at most the processors at hand; 0 and 1 mean the calling thread only.
    pub threads: usize,
}
impl Options {
    /// Tests take the number asked for.
    pub(crate) fn hands(&self) -> usize {
        self.cut(if cfg!(test) { || 64 } else { sys::processors })
    }
    pub(crate) fn cut(&self, most: fn() -> usize) -> usize {
        if self.threads < 2 {
            1
        } else {
            self.threads.min(most()).min(64)
        }
    }
}
