//! AES-NI and PCLMULQDQ. This is the crate's only unsafe code.
//!
//! The module is compiled only if both features are enabled for the whole build, and SSE2 is part
//! of x86-64. None of the intrinsics takes a pointer, so they have no other precondition.
#![allow(unsafe_code)]

use std::arch::x86_64::{
    __m128i, _mm_aesenc_si128, _mm_aesenclast_si128, _mm_and_si128, _mm_clmulepi64_si128,
    _mm_shuffle_epi32, _mm_slli_si128, _mm_xor_si128,
};
use std::mem::transmute;
use std::ops::{BitAnd, BitXor};

use vrf_primitives::aes;

/// The name of the backend that this build uses for AES and field arithmetic.
pub const NAME: &str = "x86-64 (AES-NI, PCLMULQDQ)";

/// A string of 128 bits.
#[derive(Clone, Copy)]
pub struct Block(__m128i);

impl Block {
    #[inline]
    pub const fn new(bits: u128) -> Self {
        // SAFETY: both types are 16 bytes, and every bit pattern is valid for each.
        Self(unsafe { transmute::<u128, __m128i>(bits) })
    }

    #[inline]
    pub const fn bits(self) -> u128 {
        // SAFETY: as in `new`.
        unsafe { transmute::<__m128i, u128>(self.0) }
    }

    #[inline]
    pub fn swap_halves(self) -> Self {
        // SAFETY: SSE2 is enabled.
        Self(unsafe { _mm_shuffle_epi32::<0b01_00_11_10>(self.0) })
    }
}

impl BitXor for Block {
    type Output = Self;

    #[inline]
    fn bitxor(self, other: Self) -> Self {
        // SAFETY: SSE2 is enabled.
        Self(unsafe { _mm_xor_si128(self.0, other.0) })
    }
}

impl BitAnd for Block {
    type Output = Self;

    #[inline]
    fn bitand(self, other: Self) -> Self {
        // SAFETY: SSE2 is enabled.
        Self(unsafe { _mm_and_si128(self.0, other.0) })
    }
}

impl aes::Block for Block {
    #[inline]
    fn from_bits(bits: u128) -> Self {
        Self::new(bits)
    }

    #[inline]
    fn to_bits(self) -> u128 {
        self.bits()
    }

    #[inline]
    fn xor(self, other: Self) -> Self {
        self ^ other
    }

    #[inline]
    fn round(blocks: &mut [Self], key: Self) {
        for block in blocks {
            // SAFETY: AES-NI is enabled.
            block.0 = unsafe { _mm_aesenc_si128(block.0, key.0) };
        }
    }

    #[inline]
    fn last_round(blocks: &mut [Self], key: Self) {
        for block in blocks {
            // SAFETY: AES-NI is enabled.
            block.0 = unsafe { _mm_aesenclast_si128(block.0, key.0) };
        }
    }
}

/// Multiplies modulo X^128 + X^7 + X^2 + X + 1.
#[inline]
pub fn field_mul(a: Block, b: Block) -> Block {
    let low = clmul::<0x00>(a, b);
    let middle = clmul::<0x01>(a, b) ^ clmul::<0x10>(a, b);
    let high = clmul::<0x11>(a, b);
    low ^ times_x64(middle ^ times_x64(high))
}

/// Multiplies by X^64 in the field.
#[inline]
fn times_x64(a: Block) -> Block {
    // SAFETY: SSE2 is enabled.
    let shifted = Block(unsafe { _mm_slli_si128::<8>(a.0) });
    shifted ^ clmul::<0x01>(a, Block::new(0x87))
}

/// The carry-less product of two halves. Bit 0 of `HALVES` picks that of `a`, and bit 4 that of `b`.
#[inline]
fn clmul<const HALVES: i32>(a: Block, b: Block) -> Block {
    // SAFETY: PCLMULQDQ is enabled.
    Block(unsafe { _mm_clmulepi64_si128::<HALVES>(a.0, b.0) })
}

#[cfg(test)]
#[path = "portable.rs"]
mod portable;

/// Each operation agrees with the portable backend, which is the one proved in Lean.
#[cfg(test)]
mod tests {
    use vrf_primitives::aes::{Block as _, PARALLEL_BLOCKS};
    use vrf_primitives::keccak::Xof;

    use super::{Block, NAME, field_mul, portable};

    /// Zero, all ones, each single bit and pseudorandom words.
    fn words() -> Vec<u128> {
        let mut stream = Xof::shake128().with(b"backend").finish();
        let random = (0..400).map(|_| u128::from_le_bytes(stream.read()));
        let single = (0..128).map(|i| 1 << i);
        [0, !0]
            .into_iter()
            .chain(single)
            .chain(random)
            .step_by(if cfg!(miri) { 40 } else { 1 })
            .collect()
    }

    #[test]
    fn names_differ() {
        assert_ne!(NAME, portable::NAME);
    }

    #[test]
    fn word_operations() {
        let words = words();
        for &a in &words {
            let (x, p) = (Block::new(a), portable::Block::new(a));
            assert_eq!((x.bits(), Block::from_bits(a).to_bits()), (a, a));
            assert_eq!(x.swap_halves().bits(), p.swap_halves().bits());
            for &b in &words {
                let (y, q) = (Block::new(b), portable::Block::new(b));
                assert_eq!((x ^ y).bits(), (p ^ q).bits());
                assert_eq!(x.xor(y).bits(), p.xor(q).bits());
                assert_eq!((x & y).bits(), (p & q).bits());
                assert_eq!(field_mul(x, y).bits(), portable::field_mul(p, q).bits());
            }
        }
    }

    #[test]
    fn rounds() {
        let words = words();
        for len in 0..=PARALLEL_BLOCKS {
            for window in words.windows(len + 1) {
                let (key, blocks) = (window[0], &window[1..]);
                let mut x: Vec<_> = blocks.iter().map(|&b| Block::new(b)).collect();
                let mut p: Vec<_> = blocks.iter().map(|&b| portable::Block::new(b)).collect();
                for last in [false, true] {
                    if last {
                        Block::last_round(&mut x, Block::new(key));
                        portable::Block::last_round(&mut p, portable::Block::new(key));
                    } else {
                        Block::round(&mut x, Block::new(key));
                        portable::Block::round(&mut p, portable::Block::new(key));
                    }
                    assert!(x.iter().map(|b| b.bits()).eq(p.iter().map(|b| b.bits())));
                }
            }
        }
    }
}
