//! Operations on one register of N 32-bit lanes, for work that needs many values in registers, and their portable form.
//! As in lanes.rs, time does not depend on the values in the lanes; counts, bit numbers and offsets must be public.
use super::lanes::{Bits, Lanes, Portable};
use core::ops::{BitAnd, BitOr, BitXor};

pub(crate) trait Reg: Copy + Send + Sync {
    type R: Bits;
    /// 8 or 16
    const N: usize;
    /// Whether one register of the processor holds them.
    const WHOLE: bool = true;
    /// Whether bytes can be looked up.
    fn bytes(self) -> bool;
    fn ld(self, p: &[u32], at: usize) -> Self::R;
    fn st(self, p: &mut [u32], at: usize, x: Self::R);
    fn all(self, x: u32) -> Self::R;
    fn add(self, a: Self::R, b: Self::R) -> Self::R;
    fn sub(self, a: Self::R, b: Self::R) -> Self::R;
    fn shl(self, a: Self::R, n: usize) -> Self::R;
    fn shr(self, a: Self::R, n: usize) -> Self::R;
    /// All ones in the lanes whose top bit is set.
    fn neg(self, a: Self::R) -> Self::R;
    /// All ones in the lanes where `a == b`.
    fn same(self, a: Self::R, b: Self::R) -> Self::R;
    /// The lesser and the greater of numbers under 2^31.
    fn order(self, a: Self::R, b: Self::R) -> (Self::R, Self::R);
    /// Lane i gets lane (i + n) mod N.
    fn turn(self, a: Self::R, n: usize) -> Self::R;
    /// Lane i gets lane i xor n.
    fn cross(self, a: Self::R, n: usize) -> Self::R;
    /// The even and the odd lanes of `a` followed by `b`.
    fn unzip(self, a: Self::R, b: Self::R) -> (Self::R, Self::R);
    /// The first N registers as a square, transposed.
    fn flip(self, x: [Self::R; 16]) -> [Self::R; 16];
    fn st64(self, p: &mut [u64], at: usize, x: Self::R);
    fn ld8(self, p: &[u8], at: usize) -> Self::R;
    /// `a` and `b`, swapped in the lanes where `a[0]` or `b[0]` has the bit set.
    #[inline(always)]
    fn trade(self, a: [Self::R; 2], b: [Self::R; 2], bit: usize) -> ([Self::R; 2], [Self::R; 2]) {
        let m = self.bit(a[0] | b[0], bit);
        let t = [(a[0] ^ b[0]) & m, (a[1] ^ b[1]) & m];
        ([a[0] ^ t[0], a[1] ^ t[1]], [b[0] ^ t[0], b[1] ^ t[1]])
    }
    /// Minimum of 16-bit lanes under 2^15.
    fn min16(self, a: Self::R, b: Self::R) -> Self::R;
    #[inline(always)]
    fn xor3(self, a: Self::R, b: Self::R, c: Self::R) -> Self::R {
        a ^ b ^ c
    }
    /// `a ^ (b & c)`
    #[inline(always)]
    fn xor_and(self, a: Self::R, b: Self::R, c: Self::R) -> Self::R {
        a ^ (b & c)
    }
    /// `b` where `m` is set, else `a`
    #[inline(always)]
    fn sel(self, m: Self::R, a: Self::R, b: Self::R) -> Self::R {
        a ^ ((a ^ b) & m)
    }
    /// All ones in the lanes whose bit `b` is set.
    #[inline(always)]
    fn bit(self, a: Self::R, b: usize) -> Self::R {
        self.neg(self.shl(a, 31 - b))
    }
    /// n, n + 1, ..
    #[inline(always)]
    fn iota(self, n: usize) -> Self::R {
        self.add(self.ld(&[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], 0), self.all(n as u32))
    }
    /// Bytes 1 and 3 of each lane, moved down by one.
    #[inline(always)]
    fn odd8(self, a: Self::R) -> Self::R {
        self.shr(a, 8) & self.all(0x00ff_00ff)
    }
    /// In each byte, the sum of the entries q, q - 16, .. of the first 128 bytes of `t`, from the bytes q - 16 j, for q < 128.
    fn look128(self, t: &[u32], parts: &[Self::R; 8]) -> Self::R;
    /// In each byte, entry q mod 16 of the first 16 bytes of `t`, for q < 128.
    fn shuffle(self, t: &[u32], q: Self::R) -> Self::R;
    fn add8(self, a: Self::R, b: Self::R) -> Self::R;
    /// `b` in the bytes where the top bit of `q` is set, else `a`.
    fn by_sign8(self, q: Self::R, a: Self::R, b: Self::R) -> Self::R;
    /// `a` in the bytes where bit `bit` of `q` is set, else zero.
    #[inline(always)]
    fn if_bit8(self, q: Self::R, bit: usize, a: Self::R) -> Self::R {
        self.by_sign8(self.shl(q, 7 - bit), self.all(0), a)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Plain(pub(super) Portable);
#[derive(Clone, Copy)]
pub(crate) struct Eight([u32; 8]);
macro_rules! each {
    ($i:ident => $e:expr) => {{
        let (mut o, mut $i) = ([0; 8], 0);
        while $i < 8 {
            o[$i] = $e;
            $i += 1;
        }
        Eight(o)
    }};
}
macro_rules! lanes { ($($x:ident),* => $e:expr) => { each!(i => { $(let $x = $x.0[i];)* $e }) }; }
macro_rules! bits { ($($t:ident $f:ident $o:tt;)*) => {$(
    impl $t for Eight { type Output = Eight; #[inline(always)] fn $f(self, b: Eight) -> Eight { each!(i => self.0[i] $o b.0[i]) } }
)*}; }
bits! { BitXor bitxor ^; BitAnd bitand &; BitOr bitor |; }
#[rustfmt::skip]
impl Reg for Plain {
    type R = Eight;
    const N: usize = 8;
    const WHOLE: bool = false;
    #[inline(always)] fn bytes(self) -> bool { self.0.shuffle.is_some() }
    #[inline(always)] fn look128(self, t: &[u32], q: &[Eight; 8]) -> Eight { Eight(self.0.shuffle.unwrap().look(t.first_chunk().unwrap(), [q[0].0, q[1].0, q[2].0, q[3].0, q[4].0, q[5].0, q[6].0, q[7].0])) }
    #[inline(always)] fn shuffle(self, t: &[u32], q: Eight) -> Eight { Eight(self.0.shuffle.unwrap().one(t.first_chunk().unwrap(), q.0)) }
    #[inline(always)] fn add8(self, a: Eight, b: Eight) -> Eight { Eight(add8(a.0, b.0)) }
    #[inline(always)] fn by_sign8(self, q: Eight, a: Eight, b: Eight) -> Eight { self.sel(Eight(over8([self.0.neg(0); 8], q.0)), a, b) }
    #[inline(always)] fn unzip(self, a: Eight, b: Eight) -> (Eight, Eight) { (each!(i => [a, b][i / 4].0[2 * i % 8]), each!(i => [a, b][i / 4].0[2 * i % 8 + 1])) }
    #[inline(always)] fn ld(self, p: &[u32], at: usize) -> Eight { let p = &p[at..at + 8]; each!(i => p[i]) }
    #[inline(always)] fn st(self, p: &mut [u32], at: usize, x: Eight) { p[at..at + 8].copy_from_slice(&x.0) }
    #[inline(always)] fn st64(self, p: &mut [u64], at: usize, x: Eight) { p[at..at + 4].iter_mut().zip(x.0.as_chunks().0).for_each(|(o, [a, b])| *o = *a as u64 | (*b as u64) << 32) }
    #[inline(always)] fn ld8(self, p: &[u8], at: usize) -> Eight { let p = p[at..at + 32].as_chunks().0; each!(i => u32::from_le_bytes(p[i])) }
    #[inline(always)] fn flip(self, x: [Eight; 16]) -> [Eight; 16] { let mut o = x; for j in 0..8 { o[j] = each!(i => x[i].0[j]) } o }
    #[inline(always)] fn all(self, x: u32) -> Eight { Eight([x; 8]) }
    #[inline(always)] fn add(self, a: Eight, b: Eight) -> Eight { lanes!(a, b => a.wrapping_add(b)) }
    #[inline(always)] fn sub(self, a: Eight, b: Eight) -> Eight { lanes!(a, b => a.wrapping_sub(b)) }
    #[inline(always)] fn shl(self, a: Eight, n: usize) -> Eight { lanes!(a => a.wrapping_shl(n as u32)) }
    #[inline(always)] fn shr(self, a: Eight, n: usize) -> Eight { lanes!(a => a.wrapping_shr(n as u32)) }
    #[inline(always)] fn neg(self, a: Eight) -> Eight { lanes!(a => self.0.neg(a)) }
    #[inline(always)] fn same(self, a: Eight, b: Eight) -> Eight { lanes!(a, b => self.0.neg((a ^ b).wrapping_sub(1) & !(a ^ b))) }
    #[inline(always)] fn order(self, a: Eight, b: Eight) -> (Eight, Eight) {
        let d = self.sub(a, b);
        let d = d & self.neg(d);
        (self.add(b, d), self.sub(a, d))
    }
    #[inline(always)] fn turn(self, a: Eight, n: usize) -> Eight { each!(i => a.0[(i + n) % 8]) }
    #[inline(always)] fn cross(self, a: Eight, n: usize) -> Eight { each!(i => a.0[(i ^ n) % 8]) }
    #[inline(always)] fn min16(self, a: Eight, b: Eight) -> Eight { Eight(min16(a.0, b.0)) }
}
#[cfg(target_arch = "x86_64")]
pub(crate) use crate::sys::base::*;
#[cfg(not(target_arch = "x86_64"))]
pub(crate) use {narrow::*, none::*};
/// The operations of sys/base.rs for other processors, by arithmetic on whole words.
#[cfg(any(test, not(target_arch = "x86_64")))]
pub(crate) mod narrow {
    use core::array::from_fn;
    /// In both halves, which are under 2^15: a - b, or zero if that is negative.
    fn less(a: u32, b: u32) -> u32 {
        let d = (a | 0x8000_8000).wrapping_sub(b);
        let top = d & 0x8000_8000 ^ crate::sys::opaque_zero() as u32;
        d & top.wrapping_sub(top >> 15)
    }
    pub(crate) fn min16(a: [u32; 8], b: [u32; 8]) -> [u32; 8] {
        from_fn(|i| a[i].wrapping_sub(less(a[i], b[i])))
    }
    pub(crate) fn add8(a: [u32; 8], b: [u32; 8]) -> [u32; 8] {
        from_fn(|i| (a[i] & 0x7f7f_7f7f) + (b[i] & 0x7f7f_7f7f) ^ (a[i] ^ b[i]) & 0x8080_8080)
    }
    /// For a = 0 only.
    pub(crate) fn over8(a: [u32; 8], b: [u32; 8]) -> [u32; 8] {
        from_fn(|i| (b[i] >> 7 & 0x0101_0101 ^ a[i]).wrapping_mul(255))
    }
}
/// Other processors do not look up bytes.
#[cfg(not(target_arch = "x86_64"))]
mod none {
    #[derive(Clone, Copy)]
    pub(crate) enum Shuffle {}
    impl Shuffle {
        pub(crate) fn new() -> Option<Self> {
            None
        }
        pub(crate) fn look(self, _: &[u32; 32], _: [[u32; 8]; 8]) -> [u32; 8] {
            match self {}
        }
        pub(crate) fn one(self, _: &[u32; 4], _: [u32; 8]) -> [u32; 8] {
            match self {}
        }
    }
}
