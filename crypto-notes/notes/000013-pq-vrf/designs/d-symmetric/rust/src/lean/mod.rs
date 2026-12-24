//! The slim proof (design, §2; `proofs.md`, §1 and §6), with AES trees.
//!
//! The prover grows τ trees of seeds, and the final challenge Δ hides one leaf in each. For each
//! committed `u` the verifier then holds a *tag* `uΔ + v` in K, where the prover knows `v`. The
//! code calls `u` the slope of the tag and `v` its intercept.
//!
//! 1. The first message commits to the witness ([`tree`], [`vole`]) and to twelve random masks
//!    ([`crt`], [`masks`]).
//! 2. The second claims that the tags and the quadratic constraints are lines in Δ ([`line_check`]).
//! 3. The third claims that the constraints of degree 9 hold ([`degree_check`]).
//! 4. A proof of work gives Δ ([`transcript`]), and the prover opens every other leaf.
//!
//! [`prover`] and [`verifier`] run these steps in order, and are the place to start reading.

mod crt;
mod degree_check;
mod line_check;
mod masks;
mod params;
mod proof;
mod prover;
mod salt;
mod transcript;
mod tree;
mod verifier;
mod vole;

pub use params::Params;
pub use proof::Proof;
pub use prover::prove;
pub use verifier::verify;

/// The number of masks that hide the third message. They come first.
const DEGREE_MASKS: usize = crate::ascon::DEGREE - 1;
/// The number of line checks, each of which has a mask of its own.
const LINES: usize = 4;
/// The design's M.
const MASKS: usize = DEGREE_MASKS + LINES;
