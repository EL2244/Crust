//! The public list, and the order of the sumcheck's variables.
//!
//! A *block* is 512 consecutive rows, and a *chunk* is 64 blocks. The variables are the bits of the
//! row index, in the order that suits this layout:
//!
//! | Variables | Bits of the index | They select            |
//! |-----------|-------------------|------------------------|
//! | 0 to 5    | 9 to 14           | a block of the chunk   |
//! | 6 to 14   | 7, 8, then 0 to 6 | a row of the block     |
//! | 15 on     | 15 on             | a chunk                |
//!
//! This order is part of the protocol, although only the C and Python state it.

use super::bitslice::{BLOCK_ROWS, BLOCK_VARIABLES, Combination, Tables, transpose_squares};
use super::multilinear::eq_table;
use crate::arch::Block;
use crate::field::{Gf128, dot};

pub const CHUNK_VARIABLES: usize = 6;
pub const CHUNK_BLOCKS: usize = 64;

/// A list has at least one chunk.
pub const MIN_LOG_ROWS: usize = 15;

/// A list of 2^ν rows, bit-sliced.
pub struct Rows {
    /// For each block of rows, all its columns.
    columns: Vec<Block>,
    width: usize,
    log_len: usize,
}

/// One word of each row of a block, as eight squares.
fn gather<const WORDS: usize>(rows: &[[u64; WORDS]], start: usize, word: usize) -> [Block; 64] {
    let rows = &rows[start..start + BLOCK_ROWS];
    let mut squares = [Block::splat(0); 64];
    for i in 0..64 {
        let mut words = [0; 8];
        for square in 0..8 {
            words[square] = rows[64 * square + i][word];
        }
        squares[i] = Block::new(words);
    }
    squares
}

impl Rows {
    /// Transposes a list of 2^`log_len` rows, which are strings of 64-bit words.
    pub fn new<const WORDS: usize>(log_len: usize, rows: &[[u64; WORDS]]) -> Self {
        let width = 64 * WORDS;
        let blocks = 1 << (log_len - BLOCK_VARIABLES);
        let mut columns = Vec::with_capacity(width * blocks);
        for block in 0..blocks {
            for word in 0..WORDS {
                let mut squares = gather(rows, BLOCK_ROWS * block, word);
                transpose_squares(&mut squares);
                columns.extend_from_slice(&squares);
            }
        }
        Self {
            columns,
            width,
            log_len,
        }
    }

    pub fn log_len(&self) -> usize {
        self.log_len
    }

    pub(super) fn blocks(&self) -> usize {
        1 << (self.log_len - BLOCK_VARIABLES)
    }

    /// The columns of one block.
    pub(super) fn block(&self, block: usize) -> &[Block] {
        &self.columns[block * self.width..(block + 1) * self.width]
    }

    /// The weighted sum of the columns' extensions at a point. Apart from hashing, this is the
    /// auditor's only work for each row (`public_sum` in the C).
    pub(super) fn evaluate(&self, weights: &[Gf128], point: &[Gf128]) -> Gf128 {
        let eq_block = eq_table(&point[..CHUNK_VARIABLES]);
        let eq_row = eq_table(&point[CHUNK_VARIABLES..MIN_LOG_ROWS]);
        let eq_chunk = eq_table(&point[MIN_LOG_ROWS..]);
        let combination = Combination::new(weights);
        let mut tables = Tables::new();
        let mut sum = Gf128::zero();
        for block in 0..self.blocks() {
            let values = combination.evaluate(&mut tables, self.block(block));
            let eq = eq_block[block % CHUNK_BLOCKS].mul(eq_chunk[block / CHUNK_BLOCKS]);
            sum = sum.add(dot(&values, &eq_row).mul(eq));
        }
        sum
    }
}
