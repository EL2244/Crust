//! The public matrix A (SPEC section 2). It is never stored whole.
use crate::keccak::{permute, Eight, Lane};
use crate::{mask_eq, mask_less, select, Label, Params, Q};
use std::{array::from_fn, mem::transmute};

const _: () = assert!(cfg!(target_endian = "little"));
pub const GROUP: usize = 8 * 84;

/// Eight consecutive blocks of one row, interleaved as the eight-way permutation leaves them.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct Group(pub [u16; GROUP]);
pub const ZERO: Group = Group([0; GROUP]);

/// Where column j lies in a row of groups.
pub fn slot(j: usize) -> usize {
    j / GROUP * GROUP + j % 84 / 4 * 32 + j / 84 % 8 * 4 + j % 4
}

pub fn flat(groups: &[Group]) -> &[u16] {
    // A Group is exactly GROUP values with no padding.
    unsafe { std::slice::from_raw_parts(groups.as_ptr().cast(), groups.len() * GROUP) }
}

const NONE: u32 = 0xffff;

/// In each lane's chosen group, replaces the values of Q or more by fresh ones. Reads and writes every group.
/// Gives each lane's first group that still has such a value, or NONE.
#[inline(never)]
fn replace_large(row: &mut [Group], chosen: [u32; 8], fresh: &Group) -> [u32; 8] {
    let chosen: [u16; 32] = from_fn(|i| chosen[i / 4] as u16);
    let mut first = [NONE as u16; 32];
    #[cfg(target_feature = "avx512bw")]
    unsafe {
        use std::arch::x86_64::*;
        // Without this the compiler makes memory accesses under a secret mask.
        let opaque = |mask| {
            let mut mask = _mm512_movm_epi16(mask);
            std::arch::asm!("/* {0} */", inout(zmm_reg) mask, options(pure, nomem, nostack, preserves_flags));
            mask
        };
        let (fresh, q): ([__m512i; 21], _) = (transmute(*fresh), _mm512_set1_epi16(Q as i16));
        for (g, group) in row.iter_mut().enumerate().rev() {
            let (g, mut top) = (_mm512_set1_epi16(g as i16), _mm512_setzero_si512());
            let here = _mm512_cmpeq_epi16_mask(transmute(chosen), g);
            for (x, &y) in transmute::<_, &mut [__m512i; 21]>(group).iter_mut().zip(&fresh) {
                *x = _mm512_ternarylogic_epi64(opaque(_mm512_mask_cmpge_epu16_mask(here, *x, q)), y, *x, 0xca);
                top = _mm512_max_epu16(top, *x);
            }
            let left = opaque(_mm512_cmpge_epu16_mask(top, q));
            first = transmute(_mm512_ternarylogic_epi64(left, g, transmute(first), 0xca));
        }
    }
    #[cfg(not(target_feature = "avx512bw"))]
    for (g, group) in row.iter_mut().enumerate().rev() {
        for (n, (x, &y)) in group.0.iter_mut().zip(&fresh.0).enumerate() {
            let change = mask_eq(chosen[n % 32] as u32, g as u32) & !mask_less(*x as u32, Q);
            *x = select(change, y as u32, *x as u32) as u16;
            first[n % 32] = select(mask_less(*x as u32, Q), first[n % 32] as u32, g as u32) as u16;
        }
    }
    from_fn(|lane| first[4 * lane..][..4].iter().fold(NONE, |a, &b| select(mask_less(a, b as u32), a, b as u32)))
}

/// Enough redraws for one lane of a row, except with probability 2^-144.
/// Needing r of them takes r values of Q or more among the first (entries + r - 1) that are read.
pub fn redraws(groups: usize) -> usize {
    let (mut r, mut chance) = (0, 1.0);
    while chance > 2f64.powi(-144) {
        r += 1;
        chance *= (84 * groups + r - 1) as f64 / r as f64 * 15.0 / 65536.0;
    }
    r - 1
}

pub struct Matrix {
    head: [u64; 7],
}

impl Matrix {
    pub fn new(p: &Params, seed: &[u8]) -> Self {
        let bytes = [&p.prefix(Label::Matrix), seed].concat();
        Matrix { head: from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap())) }
    }

    #[inline(never)]
    fn blocks(&self, rows: [u64; 8], blocks: [u64; 8], counters: [u64; 8], out: &mut Group) {
        let mut a = [Eight::splat(0); 25];
        for i in 0..7 {
            a[i] = Eight::splat(self.head[i]);
        }
        (a[7], a[8], a[9]) = unsafe { (transmute(rows), transmute(blocks), transmute(counters)) };
        (a[10], a[20]) = (Eight::splat(0x1f), Eight::splat(0x80 << 56));
        let a = permute(a);
        let out: &mut [Eight; 21] = unsafe { transmute(out) };
        for i in 0..21 {
            out[i] = a[i];
        }
    }

    /// Fills out with a row whose number is secret. Each of the eight lanes makes the given number of
    /// redraws, needed or not. If a lane needs more it makes them, so the row is always right.
    pub fn secret_row(&self, row: u32, redraws: usize, out: &mut [Group]) {
        let rows = [row as u64; 8];
        for (g, group) in out.iter_mut().enumerate() {
            self.blocks(rows, from_fn(|lane| (8 * g + lane) as u64), [0; 8], group);
        }
        let (mut chosen, mut counters, mut fresh) = ([NONE; 8], [0; 8], ZERO);
        for done in 0.. {
            let next = replace_large(out, chosen, &fresh);
            let unfinished = next.iter().fold(0, |any, &g| any | !mask_eq(g, NONE));
            if std::hint::black_box(unfinished | mask_less(done, redraws as u32)) == 0 {
                return;
            }
            counters = from_fn(|lane| (counters[lane] & mask_eq(next[lane], chosen[lane]) as u64) + 1);
            chosen = next;
            self.blocks(rows, from_fn(|lane| 8 * chosen[lane] as u64 + lane as u64), counters, &mut fresh);
        }
    }

    /// Fills out[n] with the group whose (row, group number) is at(n).
    pub fn expand(&self, at: impl Fn(usize) -> (usize, usize), out: &mut [Group]) {
        let mut redraw = Vec::new();
        for (n, group) in out.iter_mut().enumerate() {
            let (row, g) = at(n);
            self.blocks([row as u64; 8], from_fn(|lane| (8 * g + lane) as u64), [0; 8], group);
            let mut top = [0; 32];
            for part in group.0.chunks_exact(32) {
                top = from_fn(|i| part[i].max(top[i]));
            }
            let too_large = |values: &[u16]| values.iter().fold(false, |any, &x| any | (x >= Q as u16));
            if too_large(&top) {
                redraw.extend((0..8).filter(|lane| too_large(&top[4 * lane..][..4])).map(|lane| (n, lane)));
            }
        }
        let (mut counter, mut fresh) = (0, ZERO);
        while !redraw.is_empty() {
            counter += 1;
            for batch in std::mem::take(&mut redraw).chunks(8) {
                let (mut rows, mut blocks) = ([0; 8], [0; 8]);
                for (i, &(n, lane)) in batch.iter().enumerate() {
                    (rows[i], blocks[i]) = (at(n).0 as u64, (8 * at(n).1 + lane) as u64);
                }
                self.blocks(rows, blocks, [counter; 8], &mut fresh);
                for (i, &(n, lane)) in batch.iter().enumerate() {
                    let mut again = false;
                    for s in (0..84).map(|j| j / 4 * 32 + j % 4) {
                        let x = &mut out[n].0[s + 4 * lane];
                        if *x >= Q as u16 {
                            *x = fresh.0[s + 4 * i];
                            again |= *x >= Q as u16;
                        }
                    }
                    if again {
                        redraw.push((n, lane));
                    }
                }
            }
        }
    }
}
