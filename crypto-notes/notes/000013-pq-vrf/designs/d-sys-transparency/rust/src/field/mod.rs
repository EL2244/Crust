//! The two binary fields. In both, bit i of an element is its coefficient of X^i.

mod gf128;
mod gf320;

pub use gf128::{Gf128, Unreduced, dot};
pub use gf320::Gf320;
