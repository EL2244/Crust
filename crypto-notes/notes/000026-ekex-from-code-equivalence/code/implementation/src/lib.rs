//! eKEX: an interactive key exchange from permutation equivalence of self-orthogonal codes. See SPEC.md and README.md.
#![deny(unsafe_code, missing_docs)]
#![allow(clippy::needless_range_loop, clippy::precedence, clippy::unit_arg)]

mod entropy;
mod scheme;
mod session;
#[allow(unsafe_code)]
mod sys;
#[cfg(test)]
mod tests;

pub use entropy::*;
pub use scheme::params::Params;
pub use session::*;
pub use sys::{forbid_dumps, WipingAllocator};
/// The kernels of this build.
pub const BACKEND: &str = sys::BACKEND;
