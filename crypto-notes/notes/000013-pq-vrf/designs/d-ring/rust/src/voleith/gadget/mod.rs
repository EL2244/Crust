//! The bilinear algorithm behind the residue masks, as in `d-symmetric/crtmask.py`.
//!
//! For a mask u in K, the polynomial uΔ has 127 + b coefficients. Its residues
//! modulo the groups' moduli p_i account for b of them. The other 127 come from
//! residues at small places, which cost 312 products of bits. So in K,
//!
//! ```text
//! uΔ = (a linear map of the residues of uΔ modulo the p_i) + Σ f_e(u) g_e(Δ) W_e.
//! ```
//!
//! The tables are public, and a test derives them. Polynomials over F_2 are written
//! as integers, and linear maps are given by their values on single bits.

#[cfg(test)]
mod derive;
mod tables;

pub use tables::*;

use crate::params::GROUPS;

/// The moduli p_i, which are the first irreducible polynomials of degree 11.
pub const MODULI: [u64; GROUPS] = [
    0x805, 0x817, 0x82b, 0x82d, 0x847, 0x863, 0x865, 0x871, 0x87b, 0x88d, 0x895,
];

/// The product of the p_i.
pub const MODULUS: u128 = 0x021383f9101318ac62c247a7a751124f;
