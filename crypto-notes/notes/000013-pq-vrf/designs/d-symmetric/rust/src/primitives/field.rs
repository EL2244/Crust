//! The field `K = F_2[X] / (X^128 + X^7 + X^2 + X + 1)`.
#![expect(clippy::suspicious_arithmetic_impl, reason = "addition in K is XOR")]

use std::ops::{Add, AddAssign, Mul};

use super::backend::field_mul;
use super::bits::mask;
use super::block::Block;

/// An element of K. Bit `i` is the coefficient of X^i.
#[derive(Clone, Copy)]
pub struct Gf128(pub Block);

impl Gf128 {
    pub const ZERO: Self = Self::new(0);
    pub const ONE: Self = Self::new(1);

    #[inline]
    pub const fn new(bits: u128) -> Self {
        Self(Block::new(bits))
    }

    #[inline]
    pub const fn bits(self) -> u128 {
        self.0.bits()
    }

    /// Raises to the power 2^128 − 2, which inverts every element but zero.
    pub fn invert(self) -> Self {
        let (mut square, mut power) = (self, Self::ONE);
        for _ in 0..127 {
            square = square * square;
            power = power * square;
        }
        power
    }

    /// The inner product of two lists of one length.
    #[inline]
    pub fn dot(a: &[Self], b: &[Self]) -> Self {
        assert!(a.len() == b.len());
        let mut sum = Self::ZERO;
        for i in 0..a.len() {
            sum += a[i] * b[i];
        }
        sum
    }
}

impl From<bool> for Gf128 {
    #[inline]
    fn from(bit: bool) -> Self {
        Self::new(bit as u128)
    }
}

impl Add for Gf128 {
    type Output = Self;

    #[inline]
    fn add(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }
}

impl AddAssign for Gf128 {
    #[inline]
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

impl Mul for Gf128 {
    type Output = Self;

    #[inline]
    fn mul(self, other: Self) -> Self {
        Self(field_mul(self.0, other.0))
    }
}

/// Multiplication by a secret bit.
impl Mul<bool> for Gf128 {
    type Output = Self;

    #[inline]
    fn mul(self, bit: bool) -> Self {
        Self(self.0 & Block::new(mask(bit)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// GHASH uses the same field, with the bits of each element in the opposite order.
    #[test]
    fn matches_ghash_in_gcm_test_case_2() {
        let element = |bits: u128| Gf128::new(bits.reverse_bits());
        let key = element(0x66e94bd4ef8a2c3b884cfa59ca342b2e);
        let ciphertext = element(0x0388dace60b6a392f328c2b971b2fe78);
        let lengths = element(128);
        assert_eq!(
            ((ciphertext * key + lengths) * key).bits(),
            element(0xf38cbb1ad69223dcc3457ae5b6b0f885).bits()
        );
    }

    #[test]
    fn inverts() {
        for x in [1, 2, 0x87, 1 << 127, u128::MAX].map(Gf128::new) {
            assert_eq!((x * x.invert()).bits(), 1);
        }
    }

    #[test]
    #[should_panic]
    fn a_longer_second_list_is_refused() {
        Gf128::dot(&[Gf128::ZERO; 1], &[Gf128::ZERO; 2]);
    }
}
