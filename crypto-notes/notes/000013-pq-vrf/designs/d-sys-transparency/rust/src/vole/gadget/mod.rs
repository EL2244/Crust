//! The bilinear algorithm behind residue masks (d-symmetric's `crtmask.py`).
//!
//! A mask u has 128 coefficients and Δ has 121, so their product has 248. The groups of the seed
//! tree give it modulo eleven polynomials of degree 11. The other 127 bits come from small
//! *places*, at the price of 312 products `f(u)·g(Δ)` of linear forms.
//!
//! The tables are constants. A test derives them again from the moduli and the forms.

#[cfg(test)]
mod derive;
mod tables;

use super::{DELTA_BITS, GROUP_BITS};
use crate::bits::Bit;
use crate::field::Gf128;
pub use tables::{DELTA_FORMS, MASK_FORMS};
use tables::{LIFT, PRODUCT_WEIGHTS, RESIDUE_WEIGHTS, SPARE};

pub const PRODUCTS: usize = 312;
const SPARE_BITS: usize = 7;

/// What a residue bit contributes to the polynomial with those residues.
#[inline]
pub fn lift_column(bit: usize) -> Gf128 {
    Gf128::new(LIFT[bit])
}

/// The polynomial of degree below 121 with these residues.
pub fn lift(residues: u128) -> Gf128 {
    let mut sum = Gf128::zero();
    for i in 0..DELTA_BITS {
        sum = sum.add(lift_column(i).select(Bit::of_number(residues, i)));
    }
    sum
}

/// The multiple of all moduli that the top seven bits of `coins` name. It makes a mask uniform.
pub fn spare(coins: u128) -> Gf128 {
    let mut sum = Gf128::zero();
    for i in 0..SPARE_BITS {
        let bit = Bit::of_number(coins, DELTA_BITS + i);
        sum = sum.add(Gf128::new(SPARE[i]).select(bit));
    }
    sum
}

/// What the product of a residue bit of Δ and bit j of u's residue in its group contributes to uΔ.
#[inline]
pub fn residue_weight(bit: usize, j: usize) -> Gf128 {
    Gf128::new(RESIDUE_WEIGHTS[bit / GROUP_BITS][bit % GROUP_BITS + j])
}

/// What a product `f(u)·g(Δ)` contributes to uΔ.
#[inline]
pub fn product_weight(product: usize) -> Gf128 {
    Gf128::new(PRODUCT_WEIGHTS[product])
}
