//! The field `K = F_2[X] / (X^128 + X^7 + X^2 + X + 1)`.

use std::ops::{Add, AddAssign, Mul};

use super::secret;
use crate::backend;
pub use crate::backend::{dot, mul_each};

/// An element of K. Bit `i` is the coefficient of X^i.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Gf128(pub u128);

impl Gf128 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub fn from_bit(bit: u64) -> Self {
        Self(bit as u128)
    }

    /// The inverse, as the power 2^128 − 2. Zero maps to zero.
    pub fn invert(self) -> Self {
        let (mut square, mut product) = (self, Self::ONE);
        for _ in 1..128_usize {
            square = square * square;
            product = product * square;
        }
        product
    }

    /// The element if the bit is set, and else zero. The bit may be secret.
    #[inline]
    pub fn times_bit(self, bit: u64) -> Self {
        let mask = secret::mask(bit) as u128;
        Self(self.0 & (mask << 64 | mask))
    }

    /// The sum of those `terms` whose bit is set. The bits may be secret.
    pub fn subset_sum(terms: &[u128], bits: u128) -> Self {
        let mut sum = Self::ZERO;
        for i in 0..terms.len() {
            sum += Self(terms[i]).times_bit((bits >> i) as u64 & 1);
        }
        sum
    }
}

impl Add for Gf128 {
    type Output = Self;

    #[inline]
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn add(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }
}

impl AddAssign for Gf128 {
    #[inline]
    #[allow(clippy::suspicious_op_assign_impl)]
    fn add_assign(&mut self, other: Self) {
        self.0 ^= other.0;
    }
}

impl Mul for Gf128 {
    type Output = Self;

    #[inline]
    fn mul(self, other: Self) -> Self {
        backend::mul(self, other)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// GHASH has the same field, with the bits in reverse order.
    #[test]
    fn matches_test_case_2_of_the_gcm_specification() {
        let element = |x: u128| Gf128(x.reverse_bits());
        let h = element(0x66e94bd4ef8a2c3b884cfa59ca342b2e);
        let ciphertext = element(0x0388dace60b6a392f328c2b971b2fe78);
        assert_eq!(ciphertext * h, element(0x5e2ec746917062882c85b0685353deb7));
        let ghash = dot(&[ciphertext, element(128)], &[h * h, h]);
        assert_eq!(ghash, element(0xf38cbb1ad69223dcc3457ae5b6b0f885));
        assert_eq!(h * h.invert(), Gf128::ONE);
    }
}
