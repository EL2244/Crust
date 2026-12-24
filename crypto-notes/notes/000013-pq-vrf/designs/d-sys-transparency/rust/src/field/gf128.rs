use std::fmt;

pub use crate::arch::{Gf128, Unreduced};
use crate::bits::Bit;

impl Gf128 {
    #[inline]
    pub fn zero() -> Self {
        Self::new(0)
    }

    #[inline]
    pub fn one() -> Self {
        Self::new(1)
    }

    /// The element 0 or 1.
    #[inline]
    pub fn from_bit(bit: Bit) -> Self {
        Self::one().select(bit)
    }

    /// The product with a bit.
    #[inline]
    pub fn select(self, bit: Bit) -> Self {
        let mask = bit.mask() as u128;
        Self::new(self.bits() & ((mask << 64) | mask))
    }

    /// This test is for public values.
    #[inline]
    pub fn is_zero(self) -> bool {
        self.bits() == 0
    }

    /// Raises to the power 2^128 − 2, which inverts everything but zero.
    pub fn invert(self) -> Self {
        let (mut square, mut result) = (self, Self::one());
        for _ in 1..128_usize {
            square = square.mul(square);
            result = result.mul(square);
        }
        result
    }
}

/// The inner product of two equally long vectors.
pub fn dot(a: &[Gf128], b: &[Gf128]) -> Gf128 {
    let b = &b[..a.len()];
    let mut sum = Unreduced::zero();
    for i in 0..a.len() {
        sum.add_product(a[i], b[i]);
    }
    sum.reduce()
}

/// This comparison is for public values.
impl PartialEq for Gf128 {
    fn eq(&self, other: &Self) -> bool {
        self.bits() == other.bits()
    }
}

impl Eq for Gf128 {}

impl fmt::Debug for Gf128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#034x}", self.bits())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first GHASH product of test case 2 in the GCM specification, which reverses the bits.
    #[test]
    fn ghash_known_answer() {
        let element = |x: u128| Gf128::new(x.reverse_bits());
        let h = element(0x66e94bd4ef8a2c3b884cfa59ca342b2e);
        let c = element(0x0388dace60b6a392f328c2b971b2fe78);
        let product = 0x5e2ec746917062882c85b0685353deb7_u128.reverse_bits();
        assert_eq!(h.mul(c).bits(), product);
    }

    #[test]
    fn compares_all_bits() {
        assert_eq!(Gf128::new(5), Gf128::new(5));
        for i in 0..128 {
            assert_ne!(Gf128::new(1 << i), Gf128::zero());
        }
    }

    #[test]
    fn inverts() {
        for a in [1, 2, 1 << 127, u128::MAX].map(Gf128::new) {
            assert_eq!(a.mul(a.invert()).bits(), 1);
        }
    }
}
