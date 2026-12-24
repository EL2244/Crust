#![allow(unsafe_code)]

use std::arch::x86_64::{__m512i, _mm512_and_si512, _mm512_xor_si512};
use std::mem::transmute;

/// A vector of 512 bits.
#[derive(Clone, Copy)]
pub struct Block(__m512i);

impl Block {
    #[inline]
    pub fn new(words: [u64; 8]) -> Self {
        // SAFETY: both types are 64 bytes, and every bit pattern is valid in each.
        Self(unsafe { transmute::<[u64; 8], __m512i>(words) })
    }

    #[inline]
    pub fn words(self) -> [u64; 8] {
        // SAFETY: as in `new`.
        unsafe { transmute::<__m512i, [u64; 8]>(self.0) }
    }

    #[inline]
    pub fn splat(word: u64) -> Self {
        Self::new([word; 8])
    }

    #[inline]
    pub fn xor(self, other: Self) -> Self {
        // SAFETY: this module is compiled only for targets with AVX-512F.
        Self(unsafe { _mm512_xor_si512(self.0, other.0) })
    }

    #[inline]
    pub fn and(self, other: Self) -> Self {
        // SAFETY: this module is compiled only for targets with AVX-512F.
        Self(unsafe { _mm512_and_si512(self.0, other.0) })
    }

    /// Shifts each word towards its high end, by fewer than 64 places.
    #[inline]
    pub fn shift_up(self, places: u32) -> Self {
        Self::new(self.words().map(|word| word << places))
    }

    /// Shifts each word towards its low end, by fewer than 64 places.
    #[inline]
    pub fn shift_down(self, places: u32) -> Self {
        Self::new(self.words().map(|word| word >> places))
    }
}

impl Default for Block {
    fn default() -> Self {
        Self::splat(0)
    }
}
