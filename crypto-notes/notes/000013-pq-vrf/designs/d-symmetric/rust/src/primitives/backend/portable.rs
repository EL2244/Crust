//! The fallback in safe Rust, from the crate `vrf-primitives`. It indexes no table by a secret.

use std::ops::{BitAnd, BitXor};

use vrf_primitives::{aes, field};

/// The name of the backend that this build uses for AES and field arithmetic.
pub const NAME: &str = "portable";

/// A string of 128 bits.
#[derive(Clone, Copy)]
pub struct Block(u128);

impl Block {
    pub const fn new(bits: u128) -> Self {
        Self(bits)
    }

    pub const fn bits(self) -> u128 {
        self.0
    }

    pub fn swap_halves(self) -> Self {
        Self(self.0.rotate_left(64))
    }
}

impl BitXor for Block {
    type Output = Self;

    fn bitxor(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }
}

impl BitAnd for Block {
    type Output = Self;

    fn bitand(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
}

impl aes::Block for Block {
    fn from_bits(bits: u128) -> Self {
        Self(bits)
    }

    fn to_bits(self) -> u128 {
        self.0
    }

    fn xor(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }

    fn round(blocks: &mut [Self], key: Self) {
        let mut words = [0; aes::PARALLEL_BLOCKS];
        for i in 0..blocks.len() {
            words[i] = blocks[i].0;
        }
        <u128 as aes::Block>::round(&mut words, key.0);
        for i in 0..blocks.len() {
            blocks[i] = Self(words[i]);
        }
    }

    fn last_round(blocks: &mut [Self], key: Self) {
        let mut words = [0; aes::PARALLEL_BLOCKS];
        for i in 0..blocks.len() {
            words[i] = blocks[i].0;
        }
        <u128 as aes::Block>::last_round(&mut words, key.0);
        for i in 0..blocks.len() {
            blocks[i] = Self(words[i]);
        }
    }
}

/// Multiplies modulo X^128 + X^7 + X^2 + X + 1.
pub fn field_mul(a: Block, b: Block) -> Block {
    Block(field::mul(a.0, b.0))
}
