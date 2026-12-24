//! A party's error vectors, their syndromes and their inner products (SPEC sections 3 to 6).
use crate::keccak::Stream;
use crate::matrix::{flat, redraws, slot, Group, Matrix, GROUP, ZERO};
use crate::{mask_eq, mask_less, Params, Q};
use std::{array::from_fn, mem::transmute};

/// J lists of t errors. An error is a position and a value.
pub type Lists = Vec<Vec<(usize, u32)>>;

pub fn draw_lists(p: &Params, coins: &mut Stream) -> Lists {
    let mut error = || (coins.below(2 * p.k as u32) as usize, coins.below(Q));
    (0..p.j).map(|_| (0..p.t).map(|_| error()).collect()).collect()
}

/// One party's J error vectors, both as lists and as vectors of length 2k.
pub struct ErrorVectors {
    lists: Lists,
    vectors: Vec<Vec<u32>>,
}

fn reduce(x: u64) -> u32 {
    (x % Q as u64) as u32
}

/// Sixteen 32-bit totals, or sixteen pairs of signed 16-bit numbers.
#[derive(Clone, Copy, Default)]
#[repr(C, align(64))]
struct Wide([i32; 16]);
const PANEL: usize = 16;

fn wide(group: &Group) -> &[Wide; 21] {
    unsafe { transmute(group) }
}

/// Adds to each total the products of its pairs in a and b.
/// A product is at most 2^22, so overflow needs 512 non-zero secret coordinates.
#[inline(always)]
fn multiply_add<const N: usize>(total: &mut Wide, a: &[Wide; N], b: &[Wide; N]) {
    #[cfg(target_feature = "avx512vnni")]
    unsafe {
        use std::arch::x86_64::*;
        let mut t = [transmute(*total), _mm512_setzero_si512()];
        for i in 0..N {
            t[i % 2] = _mm512_dpwssd_epi32(t[i % 2], transmute(a[i]), transmute(b[i]));
        }
        *total = transmute(_mm512_add_epi32(t[0], t[1]));
    }
    #[cfg(not(target_feature = "avx512vnni"))]
    for (a, b) in a.iter().zip(b) {
        for i in 0..16 {
            total.0[i] += a.0[i] as i16 as i32 * b.0[i] as i16 as i32 + (a.0[i] >> 16) * (b.0[i] >> 16);
        }
    }
}

/// The signed 16-bit number equal to x mod Q.
fn signed(x: u16) -> i16 {
    x as i16 + (x as i16 >> 15 & 15)
}

fn signed_panel(a: &Matrix, first_row: usize, g: usize, panel: &mut [Group; PANEL]) {
    a.expand(|n| (first_row + n, g), panel);
    for group in panel {
        for x in &mut group.0 {
            *x = signed(*x) as u16;
        }
    }
}

impl ErrorVectors {
    pub fn draw(p: &Params, coins: &mut Stream) -> Self {
        assert!(p.k % 64 == 0 && p.t < 512);
        // Every error touches every position, so the addresses do not depend on it.
        let sum = |list: &Vec<(usize, u32)>| {
            let mut out = vec![[0u32; 128]; 2 * p.k / 128];
            for &(i, v) in list {
                let piece: [u32; 128] = from_fn(|n| v & mask_eq(n as u32, i as u32 % 128));
                for (n, part) in out.iter_mut().enumerate() {
                    let here = mask_eq(n as u32, i as u32 / 128);
                    for (x, y) in part.iter_mut().zip(&piece) {
                        *x += y & here;
                    }
                }
            }
            out.as_flattened().iter().map(|x| x % Q).collect()
        };
        let lists = draw_lists(p, coins);
        ErrorVectors { vectors: lists.iter().map(sum).collect(), lists }
    }

    /// Coordinate i of vector d / 2 is 256 high + low with both in -128..=128. Gives low for even d and high for odd d.
    fn digit(&self, d: usize, i: usize) -> u16 {
        let x = signed(self.vectors[d / 2][i] as u16) as i32;
        [x as i8 as i32, (x + 128) >> 8][d % 2] as u16
    }

    /// A s + s' for each error vector (s, s'). Reads the whole matrix in a fixed order.
    pub fn recipient_syndromes(&self, p: &Params, a: &Matrix) -> Vec<u32> {
        let mut digits = vec![vec![ZERO; 2 * p.j]; p.k.div_ceil(GROUP)];
        for d in 0..2 * p.j {
            for i in 0..p.k {
                digits[i / GROUP][d].0[slot(i) % GROUP] = self.digit(d, i);
            }
        }
        let (mut panel, mut syndromes) = ([ZERO; PANEL], vec![0; p.j * p.k]);
        for first in (0..p.k).step_by(PANEL) {
            let mut totals = vec![[Wide::default(); PANEL]; 2 * p.j];
            for (g, digits) in digits.iter().enumerate() {
                signed_panel(a, first, g, &mut panel);
                for (totals, digit) in totals.iter_mut().zip(digits) {
                    let digit = *wide(digit);
                    for (total, row) in totals.iter_mut().zip(&panel) {
                        multiply_add(total, &digit, wide(row));
                    }
                }
            }
            for (i, vector) in self.vectors.iter().enumerate() {
                for n in 0..PANEL {
                    let total = |d: usize| totals[d][n].0.iter().map(|&x| x as i64).sum::<i64>();
                    let product = (total(2 * i) + 256 * total(2 * i + 1) + ((Q as i64) << 32)) as u64;
                    syndromes[i * p.k + first + n] = reduce(product + vector[p.k + first + n] as u64);
                }
            }
        }
        syndromes
    }

    /// (A transposed) w + w' for each error vector (w, w'). Hashes exactly one row for each error, and the row's number
    /// enters only the hash input. An error in the second half takes row 0 times zero.
    pub fn sender_syndromes(&self, p: &Params, a: &Matrix) -> Vec<u32> {
        let (mut row, mut syndromes) = (vec![ZERO; p.k.div_ceil(GROUP)], vec![]);
        let redraws = redraws(row.len());
        for (vector, list) in self.vectors.iter().zip(&self.lists) {
            let mut total = vec![0u32; row.len() * GROUP];
            for &(i, v) in list {
                let used = mask_less(i as u32, p.k as u32);
                a.secret_row(i as u32 & used, redraws, &mut row);
                for (total, &x) in total.iter_mut().zip(flat(&row)) {
                    // 2^16 = 15 mod Q, so each term is below 2^20 and 4,096 of them fit.
                    let product = x as u32 * (v & used);
                    *total += (product >> 16) * 15 + (product & 0xffff);
                }
            }
            syndromes.extend((0..p.k).map(|j| (total[slot(j)] % Q + vector[p.k + j]) % Q));
        }
        syndromes
    }

    /// The inner product of the first half of error vector i with a syndrome of the other party.
    pub fn inner_product(&self, i: usize, syndrome: &[u32]) -> u32 {
        reduce(self.vectors[i].iter().zip(syndrome).map(|(&x, &y)| x as u64 * y as u64).sum())
    }
}
