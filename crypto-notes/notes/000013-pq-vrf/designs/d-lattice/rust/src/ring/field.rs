//! Arithmetic modulo q in 64-bit integers.
//!
//! A word has 15 bits to spare, so sums are never reduced. The largest that arises is 256 times a
//! few q, at the end of an inverse transform.

use std::ops::{Add, Mul, Sub};

use super::{centre, raise};
use crate::params::PRIME;

/// The name of the arithmetic, which benchmarks print.
pub const BACKEND: &str = "integer";

/// The number of [`Accumulator`]s that fit in registers together.
pub const LANES: usize = 4;

/// Any representative of a residue.
#[derive(Clone, Copy)]
pub struct Fq(i64);

impl Fq {
    pub const ZERO: Self = Self(0);

    /// Takes an integer of size at most q.
    pub fn new(x: i64) -> Self {
        Self(x)
    }

    /// The representative in `0..q`.
    pub fn canonical(self) -> i64 {
        // q is so close to 2⁴⁸ that dividing by that instead leaves a remainder in -q..q.
        let quotient = (self.0 + (1 << 47)) >> 48;
        raise(self.0 - quotient * PRIME)
    }
}

impl Add for Fq {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        Self(self.0 + other.0)
    }
}

impl Sub for Fq {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        Self(self.0 - other.0)
    }
}

/// A public constant w, with 2⁶⁴·w/q precomputed for Shoup's multiplication.
#[derive(Clone, Copy)]
pub struct Constant {
    value: i64,
    ratio: i64,
}

impl Constant {
    /// Takes an integer in `0..q`.
    pub const fn new(w: i64) -> Self {
        let value = centre(w);
        let ratio = (((value as i128) << 64) / PRIME as i128) as i64;
        Self { value, ratio }
    }
}

impl Mul<Constant> for Fq {
    type Output = Self;

    /// The result has size below 2q, whatever the size of `self`.
    fn mul(self, w: Constant) -> Self {
        let quotient = ((self.0 as i128 * w.ratio as i128) >> 64) as i64;
        let product = self.0.wrapping_mul(w.value);
        Self(product.wrapping_sub(quotient.wrapping_mul(PRIME)))
    }
}

/// A sum of up to 40 products, which is reduced once at the end.
#[derive(Clone, Copy)]
pub struct Accumulator(i128);

impl Accumulator {
    pub const ZERO: Self = Self(0);

    pub fn add_product(self, a: Fq, b: Fq) -> Self {
        Self(self.0 + a.0 as i128 * b.0 as i128)
    }

    /// The result has size below 3q.
    pub fn finish(self) -> Fq {
        const TWO_TO_48: Constant = Constant::new((1 << 48) - PRIME);
        // Each factor is below 17q, so the sum is below 2¹¹⁰ and its high part fits a word.
        let high = (self.0 >> 48) as i64;
        let low = self.0 as i64 & ((1 << 48) - 1);
        Fq(high) * TWO_TO_48 + Fq(low)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn representatives_near_multiples_of_the_prime_are_reduced() {
        for multiple in -4096..4096 {
            for x in [-2, -1, 0, 1, PRIME / 2, PRIME / 2 + 1] {
                assert_eq!(Fq(multiple * PRIME + x).canonical(), x.rem_euclid(PRIME));
            }
        }
    }
}
