//! The band matrix G of a coded leaf: multiplying by it, and solving for a secret set of its rows.
//!
//! A vector z is always stored as in the ciphertext, with its last bit first.

use crate::secret::Secret;
use crate::shake::word_at;
use std::arch::x86_64::{__m512i, _mm_clmulepi64_si128};
use std::array::from_fn;
use std::hint::black_box;
use std::ops::Range;
use std::simd::{prelude::*, ToBytes};

/// The number of columns in the window of a row.
const WIDTH: usize = 192;
/// One bit for each column of a window.
type Row = [u64; 3];

pub struct Band<'a> {
    pub beta: &'a [u8],
    pub slope: usize,
    pub rows: usize,
}

impl Band<'_> {
    /// The first column of the window of row i. It is a multiple of 8, and is shared by 16 rows.
    fn start(&self, i: usize) -> usize {
        8 * ((self.slope * (i / 16)) >> 19)
    }

    pub fn columns(&self) -> usize {
        self.start(self.rows - 1) + WIDTH
    }

    /// The window of row i. Its entry in column c is bit i + c of beta.
    #[inline(always)]
    fn row(&self, i: usize) -> Row {
        let at = i + self.start(i);
        bits_from(from_fn(|k| word_at(self.beta, at / 8 + 8 * k)), at % 8)
    }

    /// Adds G z to a word.
    ///
    /// Sixteen rows with one window are shifts of each other, and z is stored backwards. So their
    /// products with 48 bits of z are 16 consecutive bits of one carry-less product.
    pub fn add_product(&self, z: &[u8], word: &mut [u64]) {
        let padded = Secret::from_fn(z.len() + 2, |i| z.get(i).copied().unwrap_or(0));
        for i in (0..self.rows).step_by(16) {
            let mut sum = u64x2::splat(0);
            for byte in [0, 6, 12, 18].map(|byte| self.start(i) / 8 + byte) {
                let beta = u64x2::splat(word_at(self.beta, i / 8 + byte));
                let z = u64x2::splat(word_at(&padded, z.len() - byte - 6) << 16);
                // SAFETY: the crate is compiled only for processors with this instruction.
                sum ^= u64x2::from(unsafe { _mm_clmulepi64_si128(beta.into(), z.into(), 0) });
            }
            word[i / 64] ^= ((sum[0] >> 63 | sum[1] << 1) & 0xffff) << (i % 64);
        }
    }

    /// Finds z such that G z agrees with `targets` in the rows marked in `forced`. The columns
    /// that are not pivots get their values from `free_bits`. Returns all ones if the forced rows
    /// are dependent, and zero otherwise.
    ///
    /// No branch or address depends on the three arrays.
    pub fn solve(&self, forced: &[u64], targets: &[u64], free_bits: &[u64], z: &mut [u8]) -> u64 {
        let mut system = Elimination::new(self.columns());
        let mut first = 0;
        while first < self.rows {
            let run = self.run_from(first);
            first = run.end;
            system.advance_to(self.start(run.start));
            if run.len() <= 256 {
                for i in run {
                    let is_forced = (forced[i / 64] >> (i % 64) & 1).wrapping_neg();
                    system.add_equation(is_forced, self.row(i), targets[i / 64] >> (i % 64));
                }
            } else {
                // More than 192 rows in one window are dependent, so 192 steps are enough.
                let mut queue = ForcedRows::new(self, run, forced, targets);
                for _ in 0..WIDTH {
                    let (exists, row, target) = queue.pop();
                    system.add_equation(exists, row, target);
                }
                system.dependent |= queue.any_left();
            }
        }
        system.advance_to(self.columns());

        // Substitute backwards. Bit d of `known` is the entry of z that is d columns further on.
        let mut known: Row = [0; 3];
        z.fill(0);
        for (j, &(row, target)) in system.echelon.iter().rev().enumerate() {
            known = bits_from([0, known[0], known[1], known[2]], 63);
            let free_value = !row[0] & free_bits[j / 64] >> (j % 64);
            let value = (dot(row, known) ^ target ^ free_value) & 1;
            known[0] |= value;
            z[j / 8] |= (value as u8) << (j % 8);
        }
        system.dependent
    }

    /// The rows from `first` on that share its window, or as many as a `ForcedRows` can hold.
    fn run_from(&self, first: usize) -> Range<usize> {
        let limit = self.rows.min(64 * (first / 64 + ForcedRows::WORDS));
        let mut end = first + 16;
        while end < limit && self.start(end) == self.start(first) {
            end += 16;
        }
        first..end
    }
}

// ---- Gaussian elimination in a sliding window

/// The solutions of the equations so far.
///
/// For each column c of the current window we keep a formula, z_c = <row, z> + constant, whose
/// row involves no pivot. For a column that is not a pivot, this is just z_c = z_c. The window is
/// stored cyclically: column c is formula c mod 192, and bit c mod 192 of every row.
struct Elimination {
    /// The first column of the window.
    start: usize,
    /// Word k of the row of formula j is `rows[j / 8][k][j % 8]`.
    rows: [[u64x8; 3]; WIDTH / 8],
    constants: Row,
    /// For each column that has left the window, an equation that begins there and its right
    /// side, or zeros if the column is not a pivot.
    echelon: Secret<(Row, u64)>,
    dependent: u64,
}

impl Elimination {
    fn new(columns: usize) -> Self {
        let echelon = Secret::zeros(columns);
        let mut system =
            Self { start: 0, rows: Default::default(), constants: [0; 3], echelon, dependent: 0 };
        for j in 0..WIDTH {
            system.rows[j / 8][j / 64][j % 8] = 1 << (j % 64);
        }
        system
    }

    /// Slides the window until it begins at the given column.
    fn advance_to(&mut self, start: usize) {
        for column in self.start..start {
            let j = column % WIDTH;
            let row = from_fn(|k| std::mem::take(&mut self.rows[j / 8][k][j % 8]));
            let mut equation = rotate(row, j);
            equation[0] ^= 1;
            self.echelon[column] = (equation, self.constants[j / 64] >> (j % 64) & 1);

            self.rows[j / 8][j / 64][j % 8] = 1 << (j % 64);
            self.constants[j / 64] &= !(1 << (j % 64));
        }
        self.start = start;
    }

    /// Adds the equation <row, z> = the lowest bit of `target`, if `wanted` is all ones. If it is
    /// zero, the same operations have no effect.
    fn add_equation(&mut self, wanted: u64, row: Row, target: u64) {
        let wanted = black_box(wanted);
        let shift = self.start % WIDTH;
        let row = rotate(row, WIDTH - shift);

        // Substitute the formulas into the equation.
        let mut sums = [u64x8::splat(0); 3];
        for (j, formulas) in self.rows.iter().enumerate() {
            let lanes = (row[j / 8] >> (8 * (j % 8))) as u8;
            sums = from_fn(|k| add_in_lanes(lanes, sums[k], formulas[k]));
        }
        let reduced: Row = sums.map(|sum| sum.reduce_xor() & wanted);
        let constant = black_box(((target ^ dot(row, self.constants)) & 1).wrapping_neg());

        // Its first column becomes a pivot. Remove that column from every formula.
        let (pivot, is_zero) = lowest_one(rotate(reduced, shift));
        let pivot = rotate(pivot, WIDTH - shift).map(u64x8::splat);
        let reduced = reduced.map(u64x8::splat);
        for (j, formulas) in self.rows.iter_mut().enumerate() {
            let common = formulas[0] & pivot[0] | formulas[1] & pivot[1] | formulas[2] & pivot[2];
            let lanes = common.simd_ne(u64x8::splat(0)).to_bitmask();
            *formulas = from_fn(|k| add_in_lanes(lanes as u8, formulas[k], reduced[k]));
            self.constants[j / 8] ^= lanes << (8 * (j % 8)) & constant;
        }
        self.dependent |= is_zero & wanted;
    }
}

// ---- Finding the few forced rows in a long run

/// The forced rows of a run, in order. Each `pop` makes one pass over the whole run.
struct ForcedRows<'a> {
    /// beta, from the first entry of the row that has bit 0 of the arrays.
    beta: &'a [u8],
    words: usize,
    forced: [u64; ForcedRows::WORDS],
    targets: [u64; ForcedRows::WORDS],
    /// One bit for each word of `forced` that is not zero.
    occupied: [u64; ForcedRows::WORDS / 64],
}

impl<'a> ForcedRows<'a> {
    const WORDS: usize = 512;

    fn new(band: &Band<'a>, run: Range<usize>, forced: &[u64], targets: &[u64]) -> Self {
        let first_word = run.start / 64;
        let words = run.end.div_ceil(64) - first_word;
        let restrict = |bits: &[u64]| {
            let mut copy = [0; ForcedRows::WORDS];
            copy[..words].copy_from_slice(&bits[first_word..][..words]);
            copy[0] &= u64::MAX << (run.start % 64);
            copy[words - 1] &= u64::MAX >> ((64 - run.end % 64) % 64);
            copy
        };
        let (forced, targets) = (restrict(forced), restrict(targets));
        let mut occupied = [0; ForcedRows::WORDS / 64];
        for (j, eight) in forced.chunks_exact(8).enumerate() {
            let lanes = u64x8::from_slice(eight).simd_ne(u64x8::splat(0)).to_bitmask();
            occupied[j / 8] |= lanes << (8 * (j % 8));
        }
        let beta = &band.beta[8 * first_word + band.start(run.start) / 8..];
        Self { beta, words, forced, targets, occupied }
    }

    /// All ones if a forced row is left.
    fn any_left(&self) -> u64 {
        !lowest_one(self.occupied).1
    }

    /// Removes the first forced row. Returns the arguments for `add_equation`.
    fn pop(&mut self) -> (u64, Row, u64) {
        // Pick out the first word with a forced row, its targets, and its 256 bits of beta.
        let (word, none_left) = lowest_one(self.occupied);
        let zero = u64x8::splat(0);
        let (mut forced, mut targets, mut beta) = (zero, zero, [zero; 4]);
        for j in (0..self.words).step_by(8) {
            let lanes = (word[j / 64] >> (j % 64)) as u8;
            let marks = u64x8::from_slice(&self.forced[j..]);
            forced = add_in_lanes(lanes, forced, marks);
            targets = add_in_lanes(lanes, targets, u64x8::from_slice(&self.targets[j..]));
            for (k, sum) in beta.iter_mut().enumerate() {
                let bytes = u8x64::from_slice(&self.beta[8 * (j + k)..]);
                *sum = add_in_lanes(lanes, *sum, u64x8::from_le_bytes(bytes));
            }
            add_in_lanes(lanes, marks, marks & (zero - marks)).copy_to_slice(&mut self.forced[j..]);
        }

        let forced = forced.reduce_xor();
        let word_is_done = black_box(mask_if_zero(forced & forced.wrapping_sub(1)));
        for (occupied, word) in self.occupied.iter_mut().zip(word) {
            *occupied ^= word & word_is_done;
        }
        let position = forced.trailing_zeros() as usize & 63;
        let row = bits_from(beta.map(|lanes| lanes.reduce_xor()), position);
        (!none_left, row, targets.reduce_xor() >> position)
    }
}

// ---- Strings of bits

/// Adds b to a in the given lanes. It is in assembly so that the mask never applies to a load.
#[inline(always)]
fn add_in_lanes(lanes: u8, a: u64x8, b: u64x8) -> u64x8 {
    let mut sum = __m512i::from(a);
    // SAFETY: one AVX-512 instruction on registers.
    unsafe {
        std::arch::asm!(
            "vpxorq {sum}{{{lanes}}}, {sum}, {b}",
            sum = inout(zmm_reg) sum,
            b = in(zmm_reg) __m512i::from(b),
            lanes = in(kreg) lanes,
            options(pure, nomem, nostack),
        );
    }
    sum.into()
}

#[inline(always)]
fn mask_if_zero(x: u64) -> u64 {
    ((x | x.wrapping_neg()) >> 63).wrapping_sub(1)
}

/// The string with only its lowest one kept, and a word that is all ones if the string is zero.
#[inline(always)]
fn lowest_one<const N: usize>(bits: [u64; N]) -> ([u64; N], u64) {
    let mut zero_so_far = u64::MAX;
    let lowest = bits.map(|word| {
        let word = word & zero_so_far;
        zero_so_far &= mask_if_zero(word);
        word & word.wrapping_neg()
    });
    (lowest, black_box(zero_so_far))
}

/// The 192 bits that begin at bit `shift`, which is below 64.
#[inline(always)]
fn bits_from(words: [u64; 4], shift: usize) -> Row {
    from_fn(|k| words[k] >> shift | words[k + 1] << 1 << (63 - shift))
}

/// Rotates a row so that bit `shift` becomes bit 0.
#[inline(always)]
fn rotate(row: Row, shift: usize) -> Row {
    bits_from(from_fn(|k| row[(k + shift / 64) % 3]), shift % 64)
}

#[inline(always)]
fn dot(a: Row, b: Row) -> u64 {
    (a[0] & b[0] ^ a[1] & b[1] ^ a[2] & b[2]).count_ones() as u64 & 1
}
