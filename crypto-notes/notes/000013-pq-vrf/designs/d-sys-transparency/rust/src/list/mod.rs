//! The list proof's sumcheck: one circuit, with a committed key, accepts every row of a public list.
//!
//! The protocol is in section 1 of the design's proofs.md, whose step numbers are used here. A
//! *claim* (r, w, c) says that `Σ w_n·n(r) = c`, where n(r) is the multilinear extension of wire n
//! over the rows. A random claim about the outputs is carried back to the inputs, one layer of AND
//! gates at a time.
//!
//! [`prove`] follows `prover.c`. [`constraints`] is the verifier, and runs inside
//! [`crate::vole`] on the committed key and the padded messages.

mod bitslice;
mod circuit;
mod multilinear;
mod prover;
mod rows;
#[cfg(test)]
mod tests;
mod trace;
mod verifier;
mod weights;

pub use circuit::{Builder, Circuit, Wire, wires};
pub use prover::prove;
pub use rows::{MIN_LOG_ROWS, Rows};
pub use trace::Trace;
pub use verifier::constraints;

/// The number of field elements that the prover sends for a layer of AND gates.
pub fn messages_per_layer(log_rows: usize, gates: usize) -> usize {
    2 * log_rows + 2 * multilinear::variables(gates) + 3
}
