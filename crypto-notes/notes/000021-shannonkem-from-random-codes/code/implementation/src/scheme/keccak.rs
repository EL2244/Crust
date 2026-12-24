//! Keccak-f\[1600\] on one state or on several side by side, and SHAKE256 (FIPS 202).
use super::lanes::{Lanes, Portable};
use crate::sys;

pub(crate) trait Word: Copy {
    fn xor3(self, b: Self, c: Self) -> Self;
    /// `self ^ (!b & c)`
    fn chi(self, b: Self, c: Self) -> Self;
    fn rol<const N: i32>(self) -> Self;
    fn xor_const(self, c: u64) -> Self;
}
impl Word for u64 {
    #[inline(always)]
    fn xor3(self, b: u64, c: u64) -> u64 {
        self ^ (b ^ c)
    }
    #[inline(always)]
    fn chi(self, b: u64, c: u64) -> u64 {
        self ^ (!b & c)
    }
    #[inline(always)]
    fn rol<const N: i32>(self) -> u64 {
        self.rotate_left(N as u32)
    }
    #[inline(always)]
    fn xor_const(self, c: u64) -> u64 {
        self ^ c
    }
}

#[rustfmt::skip]
pub(crate) const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

#[inline(always)]
#[rustfmt::skip]
fn round<W: Word, const A: usize, const E: usize>(mut a: &[W; A], e: &mut [W; E], rc: u64) {
    let (g, h) = (A / 24, E / 24);
    macro_rules! sum { ($x:literal) => { a[$x * g].xor3(a[($x + 5) * g], a[($x + 10) * g]).xor3(a[($x + 15) * g], a[($x + 20) * g]) }; }
    let c = [sum!(0), sum!(1), sum!(2), sum!(3), sum!(4)];
    let t = [c[1].rol::<1>(), c[2].rol::<1>(), c[3].rol::<1>(), c[4].rol::<1>(), c[0].rol::<1>()];
    // theta, rho and pi: (source lane, rotation) for each lane of a row; then chi
    macro_rules! row { ($j:literal: $($p:literal $r:literal),*) => {
        a = sys::anew(a).try_into().unwrap();
        let b = [$(a[$p * g].xor3(c[($p + 4) % 5], t[$p % 5]).rol::<$r>()),*];
        e[$j * h] = b[0].chi(b[1], b[2]).xor_const(if $j == 0 { rc } else { 0 });
        e[($j + 1) * h] = b[1].chi(b[2], b[3]);
        e[($j + 2) * h] = b[2].chi(b[3], b[4]);
        e[($j + 3) * h] = b[3].chi(b[4], b[0]);
        e[($j + 4) * h] = b[4].chi(b[0], b[1]);
    }; }
    row!(0: 0 0, 6 44, 12 43, 18 21, 24 14);
    row!(5: 3 28, 9 20, 10 3, 16 45, 22 61);
    row!(10: 1 1, 7 6, 13 25, 19 8, 20 18);
    row!(15: 4 27, 5 36, 11 10, 17 15, 23 56);
    row!(20: 2 62, 8 55, 14 39, 15 41, 21 2);
}
/// The permutation on words N / 24 apart. They do not fit in registers, so they stay in memory, and a round goes row by row.
#[inline(always)]
pub(crate) fn keccak<W: Word, const N: usize>(s: &mut [W; N]) {
    let mut a = [s[0]; 25];
    for rc in RC.as_chunks::<2>().0 {
        round(s, &mut a, rc[0]);
        round(&a, s, rc[1]);
    }
}

#[inline(never)]
pub(crate) fn keccak1(s: &mut [u64; 25]) {
    keccak(s)
}

pub(crate) const RATE: usize = 136;

/// `Lanes::sponge` with `f` as the permutation.
#[inline(always)]
pub(crate) fn sponge(f: impl Fn(&mut [u64; 25]), s: &mut [u64; 25], input: &[[u8; RATE]], out: &mut [[u8; RATE]]) {
    for b in input {
        s.iter_mut().zip(b.as_chunks().0).for_each(|(x, b)| *x ^= u64::from_le_bytes(*b));
        f(s);
    }
    for b in out {
        f(s);
        b.as_chunks_mut().0.iter_mut().zip(&*s).for_each(|(b, x)| *b = x.to_le_bytes());
    }
}
/// `out` = the first bytes of X(d, parts) = SHAKE256(d | parts).
pub(crate) fn xof(out: &mut [u8], d: u8, parts: &[&[u8]]) {
    xof_by(Portable::new(), out, d, parts)
}
/// The same, on the instruction set `f`.
pub(crate) fn xof_by(f: impl Lanes, out: &mut [u8], d: u8, parts: &[&[u8]]) {
    let mut s = [0u64; 25];
    start(f, &mut s, d, parts);
    more(f, &mut s, out);
    sys::wipe(&mut s);
}
/// Takes d | parts into a state of zeros.
pub(crate) fn start(f: impl Lanes, s: &mut [u64; 25], d: u8, parts: &[&[u8]]) {
    let at = parts.iter().fold(take(f, s, 0, &[d]), |at, p| take(f, s, at, p));
    pad(s, at)
}
/// Takes more input, from byte `at` of a block on, and gives the place of the next byte.
fn take(f: impl Lanes, s: &mut [u64; 25], at: usize, p: &[u8]) -> usize {
    let add = |s: &mut [u64; 25], at: usize, p: &[u8]| (at..).zip(p).for_each(|(i, b)| s[i / 8] ^= (*b as u64) << (i % 8 * 8));
    let (first, p) = p.split_at(p.len().min(RATE - at));
    add(s, at, first);
    if at + first.len() < RATE {
        return at + first.len();
    }
    let (whole, last) = p.as_chunks();
    f.sponge(s, &[[0; RATE]], &mut []);
    f.sponge(s, whole, &mut []);
    add(s, 0, last);
    last.len()
}
/// Ends the input.
fn pad(s: &mut [u64; 25], at: usize) {
    s[at / 8] ^= 0x1f << (at % 8 * 8);
    s[RATE / 8 - 1] ^= 1 << 63;
}
/// Reads on from the next block of 136 bytes. What is left of the last block is dropped.
pub(crate) fn more(f: impl Lanes, s: &mut [u64; 25], out: &mut [u8]) {
    let ((whole, last), mut block) = (out.as_chunks_mut(), [[0u8; RATE]]);
    f.sponge(s, &[], whole);
    if !last.is_empty() {
        f.sponge(s, &[], &mut block);
        last.copy_from_slice(&block[0][..last.len()]);
        sys::wipe(&mut block[0]);
    }
}
