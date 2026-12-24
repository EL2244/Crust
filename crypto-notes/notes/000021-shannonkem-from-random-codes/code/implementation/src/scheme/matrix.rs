//! The matrix and the slot strings. Row numbers enter the hash as data, so they may be secret.
use super::keccak::RATE;
use super::kem::SEED;
use super::lanes::{Job, Lanes};
use super::sample::STRIP;
use super::{parallel, scratch};
use crate::sys::{dispatch, Buf};
use crate::{Backend, Error, Memory};
use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// 64-bit words in a block of the hash, and in one row of a strip.
pub(crate) const BLOCK: usize = RATE / 8;
pub(crate) const PITCH: usize = STRIP / 8 + 8;
/// 128 columns of 128 rows, in pieces of 32 bits. Each `[u64; 8]` holds four rows, piece by piece.
#[derive(Clone, Copy)]
#[repr(align(64))]
pub(crate) struct Tile(pub(crate) [[[u64; 8]; 4]; 8]);
/// Row i is X(26, id | seed | i), and the rows from k on are the slot strings.
pub(crate) struct Matrix {
    /// The padded input with i = 0.
    input: [u64; SEED / 8 + 1],
    /// Words in a row, and from one sum of rows to the next.
    kw: usize,
    pitch: usize,
}
impl Matrix {
    pub(crate) fn new(k: usize, seed: &[u8], id: &[u8]) -> Matrix {
        let b = [&[26], id, seed, &[0, 0, 0, 0, 0x1f, 0]].concat();
        Matrix {
            input: core::array::from_fn(|i| u64::from_le_bytes(b.as_chunks().0[i])),
            kw: k / 64,
            pitch: (k / 64 + 24).next_multiple_of(8),
        }
    }
    /// The states for eight rows.
    #[inline(always)]
    pub(super) fn rows<S: Lanes>(&self, s: S, id: S::V) -> [S::V; 25] {
        let mut a = [s.zero(); 25];
        for (x, b) in a.iter_mut().zip(self.input) {
            *x = s.splat64(b);
        }
        a[SEED / 8] = a[SEED / 8] | s.shl64(id, 16);
        a[BLOCK - 1] = s.splat64(1 << 63);
        a
    }
    fn start<S: Lanes>(&self, s: S, rows: &[u64; 8], a: &mut [S::V; 25]) {
        s.run(
            #[inline(always)]
            || *a = self.rows(s, s.ld64(rows, 0)),
        )
    }
    /// Adds up the groups of a chunk, eight at most from number `first` on: the rows that its masks choose go to the first half of `out`, the others to the second.
    fn add_up<S: Lanes>(&self, s: S, rows: &[[u64; 8]], first: usize, masks: &[u64], out: &mut [u64]) {
        s.run(
            #[inline(always)]
            || {
                let (mut a, mut on) = ([[s.zero(); 25]; 8], [s.zero(); 8]);
                for (g, rows) in rows.iter().enumerate() {
                    self.start(s, rows, &mut a[g]);
                    on[g] = if first + g == 0 { s.ld64(masks, 0) } else { s.splat64(masks[first + g + 7]) };
                }
                for at in (0..self.kw).step_by(BLOCK) {
                    a[..rows.len()].iter_mut().for_each(|a| s.keccak8(a));
                    for c in (0..BLOCK).step_by(8) {
                        let mut x = [[s.zero(); 8]; 2];
                        for i in 0..8.min(BLOCK - c) {
                            for g in 0..8 {
                                (x[0][i], x[1][i]) = (s.xor_and(x[0][i], a[g][c + i], on[g]), x[1][i] ^ a[g][c + i]);
                            }
                        }
                        let part = s.fold8(&x[0]);
                        let x = [s.ld64(out, at + c) ^ part, s.xor3(s.ld64(out, self.pitch + at + c), part, s.fold8(&x[1]))];
                        s.st64(out, at + c, x[0]);
                        s.st64(out, self.pitch + at + c, x[1]);
                    }
                }
            },
        )
    }
    /// Gives `f` the first `blocks` blocks of 128 columns of these public rows, one block at a time.
    pub(crate) fn columns<S: Lanes>(&self, s: S, rows: &[u64], blocks: usize, mut f: impl FnMut(usize, &[Tile])) {
        s.run(
            #[inline(always)]
            || {
                let (mut a, mut x) = (vec![[s.zero(); 25]; rows.len() / 8], vec![Tile([[[0; 8]; 4]; 8]); rows.len() / 128]); // public
                a.iter_mut().zip(rows.as_chunks().0).for_each(|(a, rows)| self.start(s, rows, a));
                for c in 0..2 * blocks {
                    a.iter_mut().filter(|_| c % BLOCK == 0).for_each(|a| s.keccak8(a));
                    for (a, o) in a.iter().zip(x.iter_mut().flat_map(|x| x.0.as_flattened_mut().as_chunks_mut::<2>().0)) {
                        let a = s.to32(a[c % BLOCK]);
                        (0..8).for_each(|i| {
                            o[i / 4][c % 2 * 4 + i % 4] =
                                a[i / 4 * 8 + i % 2 * 4 + i / 2 % 2] as u64 | (a[i / 4 * 8 + i % 2 * 4 + i / 2 % 2 + 2] as u64) << 32
                        });
                    }
                    if c % 2 == 1 {
                        f(c / 2, &x)
                    }
                }
            },
        )
    }
    /// Prepares `sums`. The rows come in chunks of g groups of eight, and sum c covers all chunks before number c and a part of
    /// chunk c. The g + 7 masks of a chunk choose that part: the first rows of its first group, and the first of its other groups.
    /// Row c of the result is what sum c has over sum c - 1.
    pub(crate) fn pool<S: Lanes>(&self, s: S, mem: Memory, rows: &[u64], masks: &[u64], g: usize) -> Result<Buf<u64>, Error> {
        let (chunks, some) = (rows.as_chunks().0.chunks(g).zip(masks.chunks_exact(g + 7)), g.div_ceil(g.div_ceil(8)));
        let mut made = scratch::<u64>((chunks.len() + 1) * self.pitch, mem)?;
        for p in 0..2 {
            parallel(
                made[p * self.pitch..].chunks_exact_mut(2 * self.pitch).zip(chunks.clone().skip(p).step_by(2)),
                |(out, (rows, masks))| rows.chunks(some).enumerate().for_each(|(n, rows)| self.add_up(s, rows, n * some, masks, out)),
            );
        }
        Ok(made)
    }
    /// Row c of `out` gets bytes `from..to` of sum c.
    pub(crate) fn sums<S: Lanes>(&self, s: S, made: &[u64], [from, to]: [usize; 2], out: &mut [[u64; PITCH]]) {
        s.run(|| {
            let mut sum = [0; PITCH];
            for (o, x) in out.iter_mut().zip(made.chunks_exact(self.pitch)) {
                sum.iter_mut().zip(o).zip(&x[from / 8..to / 8]).for_each(|((sum, o), x)| (*sum, *o) = (*sum ^ x, *sum ^ x));
            }
        })
    }
    /// Groups of eight numbers that `strings` keeps.
    pub(crate) fn kept(&self) -> usize {
        self.kw + 2
    }
    /// Keeps eight rows for `add`, and gives the two numbers that follow their first `kw`.
    #[inline(always)]
    pub(crate) fn strings<S: Lanes>(&self, s: S, kw: usize, id: S::V, kept: &mut [[u64; 8]]) -> [S::V; 2] {
        let mut a = self.rows(s, id);
        for o in kept.chunks_mut(BLOCK) {
            s.keccak8(&mut a);
            for (o, a) in o.iter_mut().zip(a) {
                s.st64(o, 0, a);
            }
        }
        [s.ld64(&kept[kw], 0), s.ld64(&kept[kw + 1], 0)]
    }
    /// Adds bytes `from..to` of these rows to the rows of `out`.
    pub(crate) fn add(&self, kept: &[[u64; 8]], [from, to]: [usize; 2], out: &mut [[u64; PITCH]; 8]) {
        out.iter_mut().enumerate().for_each(|(r, o)| o.iter_mut().zip(&kept[from / 8..to / 8]).for_each(|(o, x)| *o ^= x[r]))
    }
}

/// The self-test: the start of one row, made as a slot string and as a sum of rows.
pub(crate) struct Known(pub u128);
impl Job for Known {
    type Out = Result<(), Error>;
    fn run<S: Lanes>(self, s: S) -> Self::Out {
        let seed = core::array::from_fn::<u8, SEED, _>(|i| i as u8);
        let (m, mut kept, mut sums) = (Matrix::new(128, &seed, &[0xb7]), [[0; 8]; 4], vec![[0; PITCH]; 9]);
        s.run(|| _ = m.strings(s, 2, s.splat64(1), &mut kept));
        m.add(&kept, [0, 16], sums.last_chunk_mut().unwrap());
        m.sums(s, &m.pool(s, Memory::BestEffort, &[1; 8], &[!0, !0, !0, !0, !0, !0, !0, 0], 1)?, [0, 16], &mut sums[..1]);
        #[cfg(test)]
        crate::tests::kem::spoil(&mut sums);
        if sums.iter().all(|x| x[0] as u128 | (x[1] as u128) << 64 == self.0.swap_bytes()) {
            Ok(())
        } else {
            Err(Error::SelfTest)
        }
    }
}
/// The first 16 bytes of row 1 of ShannonKEM-1 for the seed 0, 1, .., 39.
pub(crate) const KNOWN: u128 = 0xfcd3dd326616d2f7d766af08631b86be;
/// Runs a job that makes rows, once its back end has passed this test in this process.
pub(crate) fn tested<T>(b: Backend, job: impl Job<Out = Result<T, Error>>) -> Result<T, Error> {
    static PASSED: AtomicU8 = AtomicU8::new(0);
    #[inline(never)]
    fn test(b: Backend) -> Result<(), Error> {
        dispatch(b, Known(KNOWN))
    }
    let passed = &PASSED;
    #[cfg(test)]
    let passed = crate::tests::kem::passed().unwrap_or(passed);
    if passed.load(Relaxed) >> b as u8 & 1 == 0 {
        test(b)?;
        passed.fetch_or(1 << b as u8, Relaxed);
    }
    dispatch(b, job)
}
