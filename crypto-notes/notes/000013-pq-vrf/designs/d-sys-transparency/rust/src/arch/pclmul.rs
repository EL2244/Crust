#![allow(unsafe_code)]

use std::arch::x86_64::{__m128i, _mm_clmulepi64_si128, _mm_slli_si128, _mm_xor_si128};
use std::mem::transmute;

/// An element of the proofs' field K, with modulus X^128 + X^7 + X^2 + X + 1.
#[derive(Clone, Copy)]
pub struct Gf128(__m128i);

impl Gf128 {
    #[inline]
    pub fn new(bits: u128) -> Self {
        // SAFETY: both types are 16 bytes, and every bit pattern is valid in each.
        Self(unsafe { transmute::<u128, __m128i>(bits) })
    }

    #[inline]
    pub fn bits(self) -> u128 {
        // SAFETY: as in `new`.
        unsafe { transmute::<__m128i, u128>(self.0) }
    }

    #[inline]
    pub fn add(self, other: Self) -> Self {
        // SAFETY: PCLMULQDQ, which this module requires, implies SSE2.
        Self(unsafe { _mm_xor_si128(self.0, other.0) })
    }

    #[inline]
    pub fn mul(self, other: Self) -> Self {
        let mut product = Unreduced::zero();
        product.add_product(self, other);
        product.reduce()
    }

    /// Multiplies two 64-bit halves. Bit 0 of `HALVES` picks ours, and bit 4 the other's.
    #[inline]
    fn halves<const HALVES: i32>(self, other: Self) -> Self {
        // SAFETY: this module is compiled only for targets with PCLMULQDQ.
        Self(unsafe { _mm_clmulepi64_si128::<HALVES>(self.0, other.0) })
    }

    /// Multiplies by X^64.
    #[inline]
    fn times_x64(self) -> Self {
        // SAFETY: PCLMULQDQ, which this module requires, implies SSE2.
        let shifted = Self(unsafe { _mm_slli_si128::<8>(self.0) });
        shifted.add(self.halves::<0x01>(Self::new(0x87)))
    }
}

/// A sum of products, so that many can share one reduction.
#[derive(Clone, Copy)]
pub struct Unreduced {
    low: Gf128,
    /// The coefficient of X^64.
    middle: Gf128,
    /// The coefficient of X^128.
    high: Gf128,
}

impl Unreduced {
    #[inline]
    pub fn zero() -> Self {
        let zero = Gf128::new(0);
        Self {
            low: zero,
            middle: zero,
            high: zero,
        }
    }

    #[inline]
    pub fn add_product(&mut self, a: Gf128, b: Gf128) {
        self.low = self.low.add(a.halves::<0x00>(b));
        let cross = a.halves::<0x01>(b).add(a.halves::<0x10>(b));
        self.middle = self.middle.add(cross);
        self.high = self.high.add(a.halves::<0x11>(b));
    }

    #[inline]
    pub fn reduce(self) -> Gf128 {
        let upper = self.middle.add(self.high.times_x64());
        self.low.add(upper.times_x64())
    }
}

/// The product of two polynomials of degree below 64.
#[inline]
pub fn clmul(a: u64, b: u64) -> u128 {
    let product = Gf128::new(a.into()).halves::<0x00>(Gf128::new(b.into()));
    product.bits()
}
