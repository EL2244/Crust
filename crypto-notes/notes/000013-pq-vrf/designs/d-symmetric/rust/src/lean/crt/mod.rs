//! The public tables behind residue masks (`proofs.md`, §1; `gadget` in `crtmask.py`).
//!
//! For a mask `u`, the polynomial `uΔ` over F_2 has 127 + b coefficients. Its residues modulo the
//! trees' polynomials give b of them, and its residues at the small places (`PLACES` in
//! `generate.rs`) give the other 127. The latter are linear in 312 products `f(u)·g(Δ)` of linear
//! forms. So in K,
//!
//! ```text
//! uΔ = (a linear map of the trees' residues) + Σ f(u)·g(Δ)·weight.
//! ```
//!
//! Nothing here is secret. The tables are written by the test in `generate.rs`, which also checks
//! this identity.

#[cfg(test)]
mod generate;
#[rustfmt::skip]
mod tables;

pub use tables::MASK_FORMS;

use super::params::Params;

/// The number of products. For each, [`MASK_FORMS`] has the form `f` in the coefficients of `u`.
pub const PRODUCTS: usize = 312;

/// For each bit of the trees' residues, the polynomial of degree below b with that bit alone.
pub fn lifts(params: Params) -> Vec<u128> {
    match params {
        Params::Recommended => tables::RECOMMENDED_LIFT.to_vec(),
        Params::Fast => tables::FAST_LIFT.to_vec(),
        Params::Slow => tables::SLOW_LIFT.to_vec(),
    }
}

/// The product of the trees' polynomials.
pub fn modulus(params: Params) -> u128 {
    match params {
        Params::Recommended => tables::RECOMMENDED_MODULUS,
        Params::Fast => tables::FAST_MODULUS,
        Params::Slow => tables::SLOW_MODULUS,
    }
}

/// For each tree in turn, what `1, X, X², …` in its residue of `uΔ` contribute to `uΔ` in K. There
/// are `2·depth − 1` entries, enough for a product of two residues that has not been reduced.
pub fn tree_weights(params: Params) -> Vec<u128> {
    match params {
        Params::Recommended => tables::RECOMMENDED_TREE_WEIGHTS.to_vec(),
        Params::Fast => tables::FAST_TREE_WEIGHTS.to_vec(),
        Params::Slow => tables::SLOW_TREE_WEIGHTS.to_vec(),
    }
}

/// For each product, the form `g` in the bits of the challenge, which are the residues of Δ.
pub fn challenge_forms(params: Params) -> [u128; PRODUCTS] {
    match params {
        Params::Recommended => tables::RECOMMENDED_CHALLENGE_FORMS,
        Params::Fast => tables::FAST_CHALLENGE_FORMS,
        Params::Slow => tables::SLOW_CHALLENGE_FORMS,
    }
}

pub fn product_weights(params: Params) -> [u128; PRODUCTS] {
    match params {
        Params::Recommended => tables::RECOMMENDED_PRODUCT_WEIGHTS,
        Params::Fast => tables::FAST_PRODUCT_WEIGHTS,
        Params::Slow => tables::SLOW_PRODUCT_WEIGHTS,
    }
}
