//! Sums of secret bits with public weights in the field, on 512 rows at once.
//!
//! A [`Block`] holds one wire on 512 rows. Bit j of a weighted sum is the XOR of the wires whose
//! weights have bit j, and the method of the four Russians finds all 128 such XORs together. The
//! tables hold secrets, but only public weights index them.

use crate::arch::Block;
use crate::field::Gf128;

pub const BLOCK_VARIABLES: usize = 9;
pub const BLOCK_ROWS: usize = 512;

const TABLE_WIRES: usize = 6;
const TABLE_SIZE: usize = 64;
/// Four tables and one set of planes fit in the first-level cache together.
const TABLES: usize = 4;
const BATCH_WIRES: usize = 24;

/// 512 field elements, as one block for each of their bits.
#[derive(Clone, Copy)]
pub struct Planes {
    low: [Block; 64],
    high: [Block; 64],
}

impl Planes {
    pub fn zero() -> Self {
        Self {
            low: [Block::splat(0); 64],
            high: [Block::splat(0); 64],
        }
    }

    /// The elements in the sumcheck's order, which puts row 128q + j at position 4j + q.
    pub fn into_elements(self) -> [Gf128; BLOCK_ROWS] {
        let (mut low, mut high) = (self.low, self.high);
        transpose_squares(&mut low);
        transpose_squares(&mut high);
        let mut elements = [Gf128::zero(); BLOCK_ROWS];
        for i in 0..64 {
            scatter(&mut elements, i, low[i], high[i]);
        }
        elements
    }
}

/// Writes the elements of rows i, 64 + i, …, 448 + i.
#[inline(always)]
fn scatter(elements: &mut [Gf128; BLOCK_ROWS], i: usize, low: Block, high: Block) {
    let (low, high) = (low.words(), high.words());
    for word in 0..8 {
        let (q, j) = (word / 2, 64 * (word % 2) + i);
        elements[4 * j + q] = Gf128::new(low[word] as u128 | (high[word] as u128) << 64);
    }
}

/// Exchanges the off-diagonal quarters of every aligned square whose side is twice `N`. The mask
/// has the bits of each square's first half.
#[inline(always)]
fn exchange<const N: usize>(rows: &mut [Block; 64], mask: u64) {
    let mask = Block::splat(mask);
    for i in 0..32 {
        let upper = i + i / N * N;
        let (a, b) = (rows[upper], rows[upper + N]);
        let difference = a.shift_down(N as u32).xor(b).and(mask);
        rows[upper + N] = b.xor(difference);
        rows[upper] = a.xor(difference.shift_up(N as u32));
    }
}

/// Transposes eight 64 × 64 bit matrices, one in each word of the blocks.
pub fn transpose_squares(rows: &mut [Block; 64]) {
    exchange::<1>(rows, 0x5555_5555_5555_5555);
    exchange::<2>(rows, 0x3333_3333_3333_3333);
    exchange::<4>(rows, 0x0f0f_0f0f_0f0f_0f0f);
    exchange::<8>(rows, 0x00ff_00ff_00ff_00ff);
    exchange::<16>(rows, 0x0000_ffff_0000_ffff);
    exchange::<32>(rows, 0x0000_0000_ffff_ffff);
}

/// Working space for a [`Combination`]: every subset sum of each six wires of a batch.
pub struct Tables([[Block; TABLE_SIZE]; TABLES]);

/// A wire, or zero beyond the last one.
#[inline(always)]
fn wire_or_zero(wires: &[Block], i: usize) -> Block {
    if i < wires.len() {
        wires[i]
    } else {
        Block::splat(0)
    }
}

/// The subset sums of three wires from place `start` on.
#[inline(always)]
fn sums(wires: &[Block], start: usize) -> [Block; 8] {
    let a = wire_or_zero(wires, start);
    let b = wire_or_zero(wires, start + 1);
    let c = wire_or_zero(wires, start + 2);
    let ab = a.xor(b);
    [Block::splat(0), a, b, ab, c, a.xor(c), b.xor(c), ab.xor(c)]
}

impl Tables {
    pub fn new() -> Self {
        Self([[Block::splat(0); TABLE_SIZE]; TABLES])
    }

    /// Takes the batch of wires from place `start` on.
    #[inline]
    fn fill(&mut self, wires: &[Block], start: usize) {
        for table in 0..TABLES {
            let low = sums(wires, start + TABLE_WIRES * table);
            let high = sums(wires, start + TABLE_WIRES * table + 3);
            for i in 0..8 {
                for j in 0..8 {
                    self.0[table][8 * i + j] = low[j].xor(high[i]);
                }
            }
        }
    }

    /// Adds the chosen entry of each table to each plane.
    #[inline]
    fn add_to(&self, subsets: &[[u8; TABLES]; 64], planes: &mut [Block; 64]) {
        for plane in 0..64 {
            let mut sum = planes[plane];
            for table in 0..TABLES {
                let subset = subsets[plane][table] as usize % TABLE_SIZE;
                sum = sum.xor(self.0[table][subset]);
            }
            planes[plane] = sum;
        }
    }
}

/// A list of public weights, prepared for summing many blocks.
pub struct Combination {
    /// For each batch, plane and table, the subset of the table's wires that the plane takes.
    subsets: Vec<[[[u8; TABLES]; 64]; 2]>,
}

/// Enters wire i of a batch in the planes that one half of its weight names.
#[inline]
fn enter(planes: &mut [[u8; TABLES]; 64], i: usize, half: u64) {
    for plane in 0..64 {
        let bit = ((half >> plane) & 1) as u8;
        planes[plane][i / TABLE_WIRES] |= bit << (i % TABLE_WIRES);
    }
}

impl Combination {
    pub fn new(weights: &[Gf128]) -> Self {
        let batches = weights.len().div_ceil(BATCH_WIRES);
        let mut subsets = vec![[[[0; TABLES]; 64]; 2]; batches];
        for i in 0..weights.len() {
            let bits = weights[i].bits();
            let planes = &mut subsets[i / BATCH_WIRES];
            enter(&mut planes[0], i % BATCH_WIRES, bits as u64);
            enter(&mut planes[1], i % BATCH_WIRES, (bits >> 64) as u64);
        }
        Self { subsets }
    }

    /// Adds the weighted sum of `wires` to `sum`.
    pub fn accumulate(&self, tables: &mut Tables, wires: &[Block], sum: &mut Planes) {
        for batch in 0..self.subsets.len() {
            tables.fill(wires, BATCH_WIRES * batch);
            tables.add_to(&self.subsets[batch][0], &mut sum.low);
            tables.add_to(&self.subsets[batch][1], &mut sum.high);
        }
    }

    /// The weighted sum of `wires` on each row, in the order of [`Planes::into_elements`].
    pub fn evaluate(&self, tables: &mut Tables, wires: &[Block]) -> [Gf128; BLOCK_ROWS] {
        let mut sum = Planes::zero();
        self.accumulate(tables, wires, &mut sum);
        sum.into_elements()
    }
}
