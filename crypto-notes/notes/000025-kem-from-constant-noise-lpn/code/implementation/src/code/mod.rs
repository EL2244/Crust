//! The error-correcting code: messages, the inner code and encoding.
//!
//! A message is six symbols, one for each block. The high parts of the symbols form a word of a
//! Reed-Solomon code of dimension 3, and their low parts add to zero.

mod candidates;
pub mod rule;
mod scores;

use crate::shake::{eight_from, first_blocks, SHAKE128};
use std::array::from_fn;
use std::simd::prelude::*;

/// The six symbols of a message, followed by two zeros.
pub type Message = u32x8;

pub struct Code {
    /// The lengths of the two parts of a symbol. The high part names the symbol's coset.
    pub high_bits: usize,
    pub low_bits: usize,
    /// The polynomial that defines the field of the high parts.
    pub modulus: u32,
    /// The factor by which a score is multiplied before it is rounded to a level.
    pub scale: i16,
    /// The numbers of finite classes of the three ranks.
    pub global_classes: usize,
    pub coset_classes: usize,
    pub deep_classes: usize,
    /// The numbers B_0, ..., B_3 in the rule for admissible tuples.
    pub budgets: [usize; 4],
}

impl Code {
    pub fn high(&self, integer: u32) -> u32 {
        (integer >> self.low_bits) & ((1 << self.high_bits) - 1)
    }

    pub fn low(&self, integer: u32) -> u32 {
        integer & ((1 << self.low_bits) - 1)
    }

    pub fn symbol(&self, high: u32, low: u32) -> u32 {
        high << self.low_bits | low
    }

    fn multiply(&self, a: u32, b: u32) -> u32 {
        (0..self.high_bits).rev().fold(0, |product, i| {
            let doubled = (product << 1) ^ ((product >> (self.high_bits - 1)) * self.modulus);
            doubled ^ ((b >> i & 1) * a)
        })
    }

    /// a / b, as a b^2 b^4 b^8 ...
    fn divide(&self, mut a: u32, mut b: u32) -> u32 {
        for _ in 1..self.high_bits {
            b = self.multiply(b, b);
            a = self.multiply(a, b);
        }
        a
    }

    /// The value at x of the quadratic that is 1 at `points[i]` and 0 at the other two points.
    fn lagrange(&self, points: [u32; 3], i: usize, x: u32) -> u32 {
        let (p, q, r) = (points[i], points[(i + 1) % 3], points[(i + 2) % 3]);
        self.divide(self.multiply(x ^ q, x ^ r), self.multiply(p ^ q, p ^ r))
    }

    /// The value at x of the quadratic with the given values at three points.
    pub fn interpolate(&self, points: [u32; 3], values: [u32; 3], x: u32) -> u32 {
        (0..3).fold(0, |sum, i| sum ^ self.multiply(values[i], self.lagrange(points, i, x)))
    }

    /// The message with the high parts of the first three integers and the low parts of all five.
    pub fn message(&self, integers: [u32; 5]) -> Message {
        let highs = from_fn(|g| self.high(integers[g]));
        let sum = integers.iter().fold(0, |sum, integer| sum ^ integer);
        let symbols: [u32; 6] = from_fn(|g| {
            let low = self.low(if g < 5 { integers[g] } else { sum });
            self.symbol(self.interpolate([0, 1, 2], highs, g as u32), low)
        });
        Message::load_or_default(&symbols)
    }
}

/// For each block, one vector for each of its bits. The bit is the inner product of this vector
/// and the block's symbol. The inner code is public.
pub struct InnerCode(pub [Vec<u32>; 6]);

impl InnerCode {
    pub fn derive(code: &Code, rows_per_block: usize, r0: &[u64; 6]) -> Self {
        Self(from_fn(|g| {
            let mut vectors = Vec::new();
            let mut index = g << 32;
            while vectors.len() < 64 * rows_per_block {
                let blocks = first_blocks(SHAKE128, r0, &[eight_from(index)]);
                index += 8;
                for lane in 0..8 {
                    for word in &blocks[..SHAKE128] {
                        let integers = [word[lane] as u32, (word[lane] >> 32) as u32];
                        vectors.extend(integers.map(|x| code.symbol(code.high(x), code.low(x))));
                    }
                }
            }
            vectors.truncate(64 * rows_per_block);
            vectors
        }))
    }

    /// Adds the last L rows of the codeword of a message.
    pub fn add_codeword(&self, message: Message, rows: &mut [u64]) {
        for (g, block) in rows.chunks_mut(rows.len() / 6).enumerate() {
            for (row, vectors) in block.iter_mut().zip(self.0[g].chunks_exact(64)) {
                for (r, vector) in vectors.iter().enumerate() {
                    *row ^= ((vector & message[g]).count_ones() as u64 & 1) << r;
                }
            }
        }
    }
}
