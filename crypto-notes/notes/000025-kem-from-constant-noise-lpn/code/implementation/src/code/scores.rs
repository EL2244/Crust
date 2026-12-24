//! Scoring all the symbols of one block, one coset at a time.
//!
//! The scores of a coset are a Walsh-Hadamard transform over the low part of the symbol, in
//! 16-bit arithmetic. The lowest 5 bits of the low part are the *lane* of a vector, the highest
//! 7 are the *slice*, and those between number the vectors of a slice.
//!
//! Addresses depend only on the inner code, which is public.

use super::rule::ranks_in;
use super::Code;
use crate::oblivious::{butterflies, largest};
use crate::secret::Secret;
use std::array::from_fn;
use std::simd::{prelude::*, Select};

const SLICES: usize = 128;

/// A symbol within its cell, as 64 * level + position - 2^15, where the position is the highest
/// six bits of the low part. A larger key is a better symbol. A vector covers 32 cells.
type Keys = i16x32;

/// One block of the noisy codeword, with its bits sorted by the slice of their vectors.
pub struct Block<'a> {
    code: &'a Code,
    /// Where the bits of each slice end.
    slice_ends: Vec<usize>,
    /// For each bit, three things about its vector in the inner code: the high part, the bits
    /// between lane and slice, and the inner products with the 32 lanes.
    highs: Vec<u16>,
    middles: Vec<u8>,
    lane_signs: Vec<u32>,
    /// For each bit, plus or minus the scale: its term in the score of the coset's first symbol.
    votes: Secret<i16>,
    /// The slices. Each has one spare vector, so that they fall in different sets of the cache.
    transform: Secret<i16x32>,
}

/// For every coset of a block, its first kept symbols. An entry is the level and the low part.
pub struct CosetLists {
    /// The entries of rank 0 for all cosets, then those of rank 1, and so on.
    pub entries: Secret<u32x16>,
    vectors_per_rank: usize,
}

impl CosetLists {
    pub fn of_rank(&self, rank: usize) -> &[u32x16] {
        &self.entries[rank * self.vectors_per_rank..][..self.vectors_per_rank]
    }
}

impl<'a> Block<'a> {
    /// Prepares a block, at coset 0, from its inner code and its rows of the noisy codeword.
    pub fn new(code: &'a Code, vectors: &[u32], rows: &[u64]) -> Self {
        let slice_len = (1 << code.low_bits) / SLICES / 32;
        let slice = |&bit: &usize| code.low(vectors[bit]) as usize >> (code.low_bits - 7);
        let mut order: Vec<usize> = (0..vectors.len()).collect();
        order.sort_by_key(slice);

        let sorted = order.iter().map(|&bit| vectors[bit]);
        let signs = |v: u32| (0..32).map(|lane| ((v & lane).count_ones() & 1) << lane).sum();
        let vote = |bit: usize| code.scale * (1 - 2 * (rows[bit / 64] >> (bit % 64) & 1) as i16);
        Self {
            code,
            slice_ends: (0..SLICES).map(|s| order.partition_point(|bit| slice(bit) <= s)).collect(),
            highs: sorted.clone().map(|v| code.high(v) as u16).collect(),
            middles: sorted.clone().map(|v| (v as usize / 32 % slice_len) as u8).collect(),
            lane_signs: sorted.map(signs).collect(),
            votes: Secret::from_fn(order.len(), |i| vote(order[i])),
            transform: Secret::zeros(SLICES * (slice_len + 1)),
        }
    }

    /// Adds `difference`, which may be secret, to the high part of the current coset.
    pub fn move_coset(&mut self, difference: u32) {
        for (vote, &high) in self.votes.iter_mut().zip(&self.highs) {
            let mut parity = high & difference as u16;
            for shift in [8, 4, 2, 1] {
                parity ^= parity >> shift;
            }
            let sign = ((parity & 1) as i16).wrapping_neg();
            *vote = (*vote ^ sign) - sign;
        }
    }

    /// The number of vectors that cover the cells of a coset.
    fn cell_groups(&self) -> usize {
        (1 << self.code.low_bits) / 64 / 32
    }

    /// Computes the keys of the current coset. For each group of 32 cells and for i = 0, ..., 7
    /// in turn, it calls `output(group, i, keys)`, where `keys[j]` is for the position 8 j + i.
    #[inline(always)]
    fn score_coset(&mut self, mut output: impl FnMut(usize, usize, [Keys; 8])) {
        let stride = self.transform.len() / SLICES;
        let slice_len = stride - 1;

        // Enter each bit, already transformed over the lanes, and transform each slice.
        let mut first = 0;
        for (s, slice) in self.transform.chunks_exact_mut(stride).enumerate() {
            let (slice, end) = (&mut slice[..slice_len], self.slice_ends[s]);
            slice.fill(i16x32::splat(0));
            if s == 0 {
                // This lowers every score by 8192, so that [-24576, 40959] fits in an i16.
                slice[0] = i16x32::splat(-8192);
            }
            let bits = self.middles[first..end].iter().zip(&self.lane_signs[first..end]);
            for ((&middle, &signs), &vote) in bits.zip(&self.votes[first..end]) {
                let vote = i16x32::splat(vote);
                slice[middle as usize] += mask16x32::from_bitmask(signs as u64).select(-vote, vote);
            }
            first = end;
            transform_slice(slice);
        }

        // Transform across the slices, as 16 x 8, and round the scores as they come.
        for middle in 0..slice_len {
            let partial: [[i16x32; 16]; 8] =
                from_fn(|j| hadamard(from_fn(|i| self.transform[(16 * j + i) * stride + middle])));
            for i in 0..16 {
                let scores: [i16x32; 8] = hadamard(from_fn(|j| partial[j][i]));
                let keys = from_fn(|j| {
                    // Two saturating doublings clip the level to 0, ..., 1023.
                    let twice = scores[j].saturating_add(scores[j]);
                    let level = twice.saturating_add(twice) & Keys::splat(!63);
                    level | Keys::splat((8 * j + i / 2) as i16)
                });
                output(i % 2 * slice_len + middle, i / 2, keys);
            }
        }
    }

    /// The entry, a level followed by a low part, for a key in the given cell.
    #[inline(always)]
    fn entry(&self, key: i16, cell: usize) -> u32 {
        ((key as u16 ^ 0x8000) as u32) << (self.code.low_bits - 6) | cell as u32
    }

    /// The entries of all symbols of the current coset.
    pub fn whole_coset(&mut self) -> Secret<u32> {
        let groups = self.cell_groups();
        let mut all = Secret::<Keys>::zeros(64 * groups);
        self.score_coset(|group, i, keys| {
            for j in 0..8 {
                all[(8 * j + i) * groups + group] = keys[j];
            }
        });
        Secret::from_fn(32 * all.len(), |low| {
            self.entry(all[low / 32][low % 32], low % (32 * groups))
        })
    }

    /// Scores every coset, in the order of a Gray code, and returns to coset 0.
    pub fn coset_lists(&mut self) -> CosetLists {
        let (cosets, groups) = (1usize << self.code.high_bits, self.cell_groups());
        let (ranks, vectors_per_rank) = (ranks_in(self.code.coset_classes), cosets / 16);
        let mut entries = Secret::zeros(ranks * vectors_per_rank);
        // The best four keys of each cell, for 16 cosets.
        let mut kept = Secret::<[Keys; 4]>::zeros(16 * groups);

        for step in 0..cosets {
            let coset = step ^ (step >> 1);
            let cells = &mut kept[coset % 16 * groups..][..groups];
            self.score_coset(|group, i, [k0, k1, k2, k3, k4, k5, k6, k7]| {
                let best = best_four(sort_four([k0, k1, k2, k3]), sort_four([k4, k5, k6, k7]));
                cells[group] = if i == 0 { best } else { best_four(cells[group], best) };
            });
            let next = (step + 1) % cosets;
            self.move_coset((coset ^ next ^ (next >> 1)) as u32);

            if step % 16 == 15 {
                // Sort these 16 cosets side by side. The odd cells are read backwards, so that
                // the runs of four fall and rise in turn.
                let lists = largest(ranks, 4 * 32 * groups, 4, |i| {
                    let cell = i / 4;
                    let rank = if cell % 2 == 0 { i % 4 } else { 3 - i % 4 };
                    let key = |lane: usize| kept[lane * groups + cell / 32][rank][cell % 32];
                    u32x16::from_array(from_fn(|lane| self.entry(key(lane), cell)))
                });
                for (rank, &sixteen) in lists.iter().enumerate() {
                    entries[rank * vectors_per_rank + coset / 16] = sixteen;
                }
            }
        }
        CosetLists { entries, vectors_per_rank }
    }
}

#[inline(always)]
fn hadamard<const N: usize>(entries: [i16x32; N]) -> [i16x32; N] {
    butterflies(entries, |a, b| (a + b, a - b))
}

/// log2(N) layers of the transform, on entries at the given distance.
#[inline(always)]
fn layers<const N: usize>(slice: &mut [i16x32], distance: usize) {
    for part in slice.chunks_exact_mut(N * distance) {
        for i in 0..distance {
            let entries: [i16x32; N] = hadamard(from_fn(|j| part[i + j * distance]));
            for j in 0..N {
                part[i + j * distance] = entries[j];
            }
        }
    }
}

#[inline(always)]
fn transform_slice(slice: &mut [i16x32]) {
    if slice.len() == 256 {
        layers::<16>(slice, 1);
        layers::<16>(slice, 16);
    } else {
        for layer in 0..slice.len().ilog2() {
            layers::<2>(slice, 1 << layer);
        }
    }
}

#[inline(always)]
fn larger_first(a: Keys, b: Keys) -> (Keys, Keys) {
    (a.simd_max(b), a.simd_min(b))
}

#[inline(always)]
fn sort_four(keys: [Keys; 4]) -> [Keys; 4] {
    let [first, a, b, last] = butterflies(keys, larger_first);
    let (second, third) = larger_first(a, b);
    [first, second, third, last]
}

/// The best four of two sorted lists of four, sorted.
#[inline(always)]
fn best_four(a: [Keys; 4], b: [Keys; 4]) -> [Keys; 4] {
    butterflies(from_fn(|i| a[i].simd_max(b[3 - i])), larger_first)
}
