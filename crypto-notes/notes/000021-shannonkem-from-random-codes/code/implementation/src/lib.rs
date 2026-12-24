#![doc = include_str!("../README.md")]
#![deny(unsafe_code, unsafe_op_in_unsafe_fn, missing_docs)]
#![allow(clippy::needless_range_loop, clippy::precedence, clippy::manual_is_multiple_of)]

#[cfg(all(debug_assertions, not(doc), not(doctest)))]
compile_error!("shannonkem must be optimized in debug builds too: see its README");

mod entropy;
mod keys;
mod options;
mod scheme;
#[allow(unsafe_code)]
mod sys;
#[cfg(test)]
mod tests;

pub use entropy::{Entropy, Hedge, SystemEntropy, DRAW_BYTES};
pub use keys::*;
pub use options::*;
