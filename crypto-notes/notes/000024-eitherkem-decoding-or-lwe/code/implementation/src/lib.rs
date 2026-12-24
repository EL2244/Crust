#![doc = include_str!("../README.md")]
#![deny(unsafe_code, unsafe_op_in_unsafe_fn, missing_docs)]
#![allow(clippy::needless_range_loop)]

#[cfg(all(debug_assertions, not(doc), not(doctest)))]
compile_error!("eitherkem must be optimized in debug builds too: see its README");

mod keys;
mod scheme;
#[allow(unsafe_code)]
mod sys;
#[cfg(test)]
mod tests;

pub use keys::*;
pub use shannonkem::{Backend, Entropy, Error, Memory, Options, SystemEntropy, DRAW_BYTES};
