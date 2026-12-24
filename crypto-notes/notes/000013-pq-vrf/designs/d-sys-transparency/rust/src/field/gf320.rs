use crate::arch::clmul;
use crate::bits::{Bit, load};

/// The labels' field, with modulus X^320 + X^4 + X^3 + X + 1. Its five words are Ascon's lanes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gf320(pub [u64; 5]);

impl Gf320 {
    pub const BITS: usize = 320;
    pub const BYTES: usize = 40;

    pub fn from_bytes(bytes: &[u8; Self::BYTES]) -> Self {
        let mut words = [0; 5];
        for i in 0..5 {
            words[i] = load(bytes, 8 * i);
        }
        Self(words)
    }

    pub fn to_bytes(self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        for i in 0..Self::BYTES {
            bytes[i] = (self.0[i / 8] >> (8 * (i % 8))) as u8;
        }
        bytes
    }

    pub fn bit(&self, index: usize) -> Bit {
        Bit::of(&self.0, index)
    }

    /// This test is for public values.
    pub fn is_zero(&self) -> bool {
        self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4] == 0
    }

    pub fn add(mut self, other: Self) -> Self {
        for i in 0..5 {
            self.0[i] ^= other.0[i];
        }
        self
    }

    pub fn mul(self, other: Self) -> Self {
        let mut wide = [0; 10];
        for i in 0..5 {
            for j in 0..5 {
                add_product(&mut wide, i + j, self.0[i], other.0[j]);
            }
        }
        for i in 0..5 {
            let overflow = wide[9 - i];
            add_product(&mut wide, 4 - i, overflow, 0b11011);
        }
        Self([wide[0], wide[1], wide[2], wide[3], wide[4]])
    }

    /// Raises to the power 2^320 − 2, which inverts everything but zero.
    pub fn invert(self) -> Self {
        let (mut square, mut result) = (self, Self([1, 0, 0, 0, 0]));
        for _ in 1..Self::BITS {
            square = square.mul(square);
            result = result.mul(square);
        }
        result
    }
}

/// Adds a·b·X^(64 at).
#[inline]
fn add_product(wide: &mut [u64; 10], at: usize, a: u64, b: u64) {
    let product = clmul(a, b);
    wide[at] ^= product as u64;
    wide[at + 1] ^= (product >> 64) as u64;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reduces_by_the_stated_modulus() {
        let x319 = Gf320([0, 0, 0, 0, 1 << 63]);
        let x = Gf320([2, 0, 0, 0, 0]);
        assert_eq!(x319.mul(x), Gf320([0b11011, 0, 0, 0, 0]));
    }

    #[test]
    fn zero_has_no_bit() {
        assert!(Gf320([0; 5]).is_zero());
        for i in 0..Gf320::BITS {
            let mut words = [0; 5];
            words[i / 64] = 1 << (i % 64);
            assert!(!Gf320(words).is_zero());
        }
    }

    #[test]
    fn inverts() {
        for i in 0..8 {
            let a = Gf320(crate::hash::seed_point(i));
            assert_eq!(a.mul(a.invert()), Gf320([1, 0, 0, 0, 0]));
        }
    }

    #[test]
    fn equal_words_do_not_make_zero() {
        for (i, j) in (0..5).flat_map(|i| (0..5).map(move |j| (i, j))) {
            let mut x = Gf320([0; 5]);
            (x.0[i], x.0[j]) = (1, 1);
            assert!(!x.is_zero());
        }
    }
}
