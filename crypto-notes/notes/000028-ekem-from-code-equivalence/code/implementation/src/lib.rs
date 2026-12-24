//! The key encapsulation mechanism eKEM. The paper is the specification; README.md relates its notation to the names used here.
#![deny(unsafe_code, missing_docs)]
#[cfg(panic = "abort")]
compile_error!("a panic must unwind: erasure and silent rejection rest on it");

mod error;
mod field;
mod kem;
mod matrix;
mod params;
mod shake;
mod steady;
#[allow(unsafe_code)]
mod sys;
#[cfg(test)]
mod tests;
mod wire;

#[cfg(feature = "testing")]
pub use error::Abort;
pub use error::Error;
pub use kem::{decaps, encaps, keygen, Key};
pub use params::Params;
pub use sys::{forbid_dumps, WipingAllocator};
pub use wire::hex;
