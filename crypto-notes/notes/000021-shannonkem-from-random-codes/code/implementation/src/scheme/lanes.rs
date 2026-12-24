//! The vector operations that the scheme is written in, and their portable implementation.
//!
//! A vector is 512 bits, seen as 8 x 64 or 16 x 32 bits. Every operation runs in time independent of the
//! values in its lanes. Shift counts, bit numbers and slice offsets must be public.
use super::keccak::{keccak1, sponge, RATE};
use super::reg::{Plain, Reg, Shuffle};
use crate::sys;
use core::ops::{BitAnd, BitOr, BitXor};

pub(crate) trait Bits: Copy + BitXor<Output = Self> + BitAnd<Output = Self> + BitOr<Output = Self> {}
impl<T: Copy + BitXor<Output = T> + BitAnd<Output = T> + BitOr<Output = T>> Bits for T {}

pub(crate) trait Lanes: Copy + Send + Sync {
    type V: Bits;
    type Reg: Reg;
    fn reg(self) -> Self::Reg;
    /// Runs `f` as a function of its own, compiled for this instruction set.
    fn run<R>(self, f: impl FnOnce() -> R) -> R;
    fn keccak8(self, s: &mut [Self::V; 25]);
    /// `keccak8` on states whose words are all turned left by `turn` < 8 bits, at an address that is a multiple of 64.
    fn keccak8_turned(self, _s: &mut [[u64; 8]; 25], _turn: usize) {
        unreachable!()
    }
    /// Lane i is the sum of the eight 64-bit lanes of `x[i]`.
    #[inline(always)]
    fn fold8(self, x: &[Self::V; 8]) -> Self::V {
        let mut o = [0; 8];
        for (o, x) in o.iter_mut().zip(x) {
            *o = self.to64(*x).iter().fold(0, |o, x| o ^ x);
        }
        self.ld64(&o, 0)
    }
    /// One state: each block of `input` is added before a permutation, and then each block of `out` is read after one.
    fn sponge(self, s: &mut [u64; 25], input: &[[u8; RATE]], out: &mut [[u8; RATE]]) {
        sponge(keccak1, s, input, out)
    }
    /// All ones if the top bit of `x` is set, else zero; the optimiser cannot see that it is a mask.
    fn neg(self, x: u32) -> u32;
    /// One, hidden likewise: the mask that takes a secret bit, which is then not made a condition.
    #[inline(always)]
    fn one(self) -> u8 {
        1 ^ self.neg(0) as u8
    }

    fn ld64(self, p: &[u64], at: usize) -> Self::V;
    fn st64(self, p: &mut [u64], at: usize, x: Self::V);
    fn ld32(self, p: &[u32], at: usize) -> Self::V;
    fn st32(self, p: &mut [u32], at: usize, x: Self::V);
    /// Eight 32-bit numbers, each widened to 64 bits.
    fn widen(self, p: &[u32], at: usize) -> Self::V;
    fn splat64(self, x: u64) -> Self::V;
    fn splat32(self, x: u32) -> Self::V;
    #[inline(always)]
    fn zero(self) -> Self::V {
        self.splat32(0)
    }

    #[inline(always)]
    fn xor3(self, a: Self::V, b: Self::V, c: Self::V) -> Self::V {
        a ^ b ^ c
    }
    /// Bytes that a look-up in registers moves as one: 4 with `draw`, 1 with `shuffle`. With 0 the functions up to `draw_or_zero` must not be called.
    const DRAW: usize = 0;
    /// Lane r of `x[g]` is a word of row 8 r + g, turned left by g bits. A 32-bit lane of register 4 j + 2 h + i gets one column of rows 32 h to 32 h + 31,
    /// the same for both h.
    fn cells(self, _x: [Self::V; 8]) -> [Self::V; 8] {
        unreachable!()
    }
    /// Registers 2 h, 2 h + 1, 2 h + 4 and 2 h + 5 of `cells` for word c of rows that are not turned, with byte i of each quarter in the place of lane i.
    fn byte_cells<const N: usize>(self, _a: &[[[u64; 8]; N]; 8], _c: usize, _h: usize) -> [Self::V; 4] {
        unreachable!()
    }
    /// From that form to lanes, where it is used.
    #[inline(always)]
    fn tall(self, a: Self::V) -> Self::V {
        a
    }
    /// In each quarter, byte `by[i] mod 16` of `a` is added to byte i of `acc`, unless `by[i]` has its top bit set.
    fn shuffle(self, _acc: Self::V, _a: Self::V, _by: &[u8; 16]) -> Self::V {
        unreachable!()
    }
    /// Entry `q mod 32` of the 32-bit lanes of `a` and `b` in the lanes that `m` marks; the others keep `q`, or get zero.
    fn draw(self, _m: u16, _q: Self::V, _a: Self::V, _b: Self::V) -> Self::V {
        unreachable!()
    }
    fn draw_or_zero(self, _m: u16, _q: Self::V, _a: Self::V, _b: Self::V) -> Self::V {
        unreachable!()
    }
    /// `a ^ (b & c)`
    fn xor_and(self, a: Self::V, b: Self::V, c: Self::V) -> Self::V;
    /// `b` where `m` is set, else `a`
    fn sel(self, m: Self::V, a: Self::V, b: Self::V) -> Self::V;

    fn sub64(self, a: Self::V, b: Self::V) -> Self::V;
    fn shl64(self, a: Self::V, n: u32) -> Self::V;
    fn shr64(self, a: Self::V, n: u32) -> Self::V;
    fn rol64<const N: i32>(self, a: Self::V) -> Self::V;
    /// All ones in the 64-bit lanes whose top bit is set.
    fn neg64(self, a: Self::V) -> Self::V;

    fn add32(self, a: Self::V, b: Self::V) -> Self::V;
    fn sub32(self, a: Self::V, b: Self::V) -> Self::V;
    fn shl32(self, a: Self::V, n: u32) -> Self::V;
    fn shr32(self, a: Self::V, n: u32) -> Self::V;
    /// All ones in the 32-bit lanes whose bit `b` is set.
    fn bit(self, a: Self::V, b: u32) -> Self::V;
    /// Bit `b` of each 32-bit lane, packed.
    fn test(self, a: Self::V, b: u32) -> u16;
    /// `test` of the top bit, for a draw.
    #[inline(always)]
    fn tops(self, a: Self::V) -> u16 {
        self.test(a, 31)
    }
    /// Lane i of `b` if bit i of `m` is set, else of `a`.
    fn blend(self, m: u16, a: Self::V, b: Self::V) -> Self::V;
    /// 32-bit lanes N .. N + 16 of `a` followed by `b`.
    fn slide<const N: i32>(self, a: Self::V, b: Self::V) -> Self::V;

    /// The number of ones in each byte.
    fn ones8(self, a: Self::V) -> Self::V;
    /// The sum of the four bytes of each 32-bit lane.
    fn sum8(self, a: Self::V) -> Self::V;

    #[inline(always)]
    fn to64(self, x: Self::V) -> [u64; 8] {
        let mut o = [0; 8];
        self.st64(&mut o, 0, x);
        o
    }
    #[inline(always)]
    fn to32(self, x: Self::V) -> [u32; 16] {
        let mut o = [0; 16];
        self.st32(&mut o, 0, x);
        o
    }
    /// 0, 1, .., 15
    #[inline(always)]
    fn iota(self) -> Self::V {
        self.ld32(&[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], 0)
    }
}

/// Work that can run on any instruction set.
pub(crate) trait Job {
    type Out;
    fn run<S: Lanes>(self, s: S) -> Self::Out;
}

/// Plain arrays. `nil` is zero, read at run time; a mask that selects is xored with it, so the compiler cannot tell that
/// it is a mask and has no ground to turn a selection into a branch.
#[derive(Clone, Copy)]
pub(crate) struct Portable {
    nil: u64,
    pub(crate) shuffle: Option<Shuffle>,
}
impl Portable {
    pub(crate) fn new() -> Self {
        Portable { nil: sys::opaque_zero(), shuffle: Shuffle::new() }
    }
}
#[derive(Clone, Copy)]
pub(crate) struct Array(pub(crate) [u32; 16]);

macro_rules! each {
    ($n:expr, $i:ident => $e:expr) => {{
        let mut o = [0; $n];
        let mut $i = 0;
        while $i < $n {
            o[$i] = $e;
            $i += 1;
        }
        o
    }};
}
macro_rules! op {
    ($t:ident, $f:ident, $o:tt) => {
        impl $t for Array {
            type Output = Array;
            #[inline(always)]
            fn $f(self, b: Array) -> Array {
                Array(each!(16, i => self.0[i] $o b.0[i]))
            }
        }
    };
}
op!(BitXor, bitxor, ^);
op!(BitAnd, bitand, &);
op!(BitOr, bitor, |);
macro_rules! lanes {
    (32, $($x:ident),* => $e:expr) => { Array(each!(16, i => { $(let $x = $x.0[i];)* $e })) };
    (64, $($x:ident),* => $e:expr) => {{ $(let $x = sys::as64($x.0);)* Array(sys::from64(each!(8, i => { $(let $x = $x[i];)* $e }))) }};
}

#[rustfmt::skip]
impl Lanes for Portable {
    type V = Array;
    type Reg = Plain;
    #[inline(always)] fn reg(self) -> Plain { Plain(self) }
    fn keccak8(self, s: &mut [Array; 25]) {
        for l in 0..8 {
            let mut t = [0; 25];
            for i in 0..25 {
                t[i] = s[i].0[2 * l] as u64 | (s[i].0[2 * l + 1] as u64) << 32;
            }
            keccak1(&mut t);
            for i in 0..25 {
                (s[i].0[2 * l], s[i].0[2 * l + 1]) = (t[i] as u32, (t[i] >> 32) as u32);
            }
        }
    }
    #[inline(always)]
    fn test(self, a: Array, b: u32) -> u16 {
        let (a, mut o) = (self.shl32(a, 31 - b), [0; 4]);
        for i in 0..16 {
            o[i % 4] |= a.0[i] >> 31 << (i / 4 * 4);
        }
        (o[0] | o[1] << 1 | o[2] << 2 | o[3] << 3) as u16
    }
    #[inline(always)]
    fn ones8(self, mut a: Array) -> Array {
        for a in &mut a.0 {
            *a = a.wrapping_sub(*a >> 1 & 0x5555_5555);
            *a = (*a & 0x3333_3333).wrapping_add(*a >> 2 & 0x3333_3333);
            *a = a.wrapping_add(*a >> 4) & 0x0f0f_0f0f;
        }
        a
    }
    #[inline(always)] fn run<R>(self, f: impl FnOnce() -> R) -> R {
        #[inline(never)]
        fn go<R>(f: impl FnOnce() -> R) -> R { f() }
        go(f)
    }
    #[inline(always)] fn neg(self, x: u32) -> u32 { (x as i32 >> 31) as u32 ^ self.nil as u32 }
    #[inline(always)] fn ld64(self, p: &[u64], at: usize) -> Array { let p = &p[at..at + 8]; Array(sys::from64(each!(8, i => p[i]))) }
    #[inline(always)] fn st64(self, p: &mut [u64], at: usize, x: Array) { p[at..at + 8].copy_from_slice(&sys::as64(x.0)) }
    #[inline(always)] fn ld32(self, p: &[u32], at: usize) -> Array { let p = &p[at..at + 16]; Array(each!(16, i => p[i])) }
    #[inline(always)] fn st32(self, p: &mut [u32], at: usize, x: Array) { p[at..at + 16].copy_from_slice(&x.0) }
    #[inline(always)] fn widen(self, p: &[u32], at: usize) -> Array { let p = &p[at..at + 8]; Array(sys::from64(each!(8, i => p[i] as u64))) }
    #[inline(always)] fn splat64(self, x: u64) -> Array { Array(sys::from64([x; 8])) }
    #[inline(always)] fn splat32(self, x: u32) -> Array { Array([x; 16]) }
    #[inline(always)] fn xor_and(self, a: Array, b: Array, c: Array) -> Array { a ^ (b & c) }
    #[inline(always)] fn sel(self, m: Array, a: Array, b: Array) -> Array { a ^ ((a ^ b) & m) }
    #[inline(always)] fn sub64(self, a: Array, b: Array) -> Array { lanes!(64, a, b => a.wrapping_sub(b)) }
    #[inline(always)] fn shl64(self, a: Array, n: u32) -> Array { lanes!(64, a => a.wrapping_shl(n)) }
    #[inline(always)] fn shr64(self, a: Array, n: u32) -> Array { lanes!(64, a => a.wrapping_shr(n)) }
    #[inline(always)] fn rol64<const N: i32>(self, a: Array) -> Array { lanes!(64, a => a.rotate_left(N as u32)) }
    #[inline(always)] fn neg64(self, a: Array) -> Array { lanes!(64, a => (a as i64 >> 63) as u64 ^ self.nil) }
    #[inline(always)] fn add32(self, a: Array, b: Array) -> Array { lanes!(32, a, b => a.wrapping_add(b)) }
    #[inline(always)] fn sub32(self, a: Array, b: Array) -> Array { lanes!(32, a, b => a.wrapping_sub(b)) }
    #[inline(always)] fn shl32(self, a: Array, n: u32) -> Array { lanes!(32, a => a.wrapping_shl(n)) }
    #[inline(always)] fn shr32(self, a: Array, n: u32) -> Array { lanes!(32, a => a.wrapping_shr(n)) }
    #[inline(always)] fn bit(self, a: Array, b: u32) -> Array { lanes!(32, a => self.neg(a.wrapping_shl(31 - b))) }
    #[inline(always)] fn blend(self, m: u16, a: Array, b: Array) -> Array {
        self.sel(Array(each!(16, i => self.neg((m as u32 & 1 << i).wrapping_sub(1)))), b, a)
    }
    #[inline(always)] fn slide<const N: i32>(self, a: Array, b: Array) -> Array { Array(each!(16, i => [a.0, b.0][(i + N as usize) / 16][(i + N as usize) % 16])) }
    #[inline(always)] fn sum8(self, a: Array) -> Array {
        lanes!(32, a => { let a = (a & 0x00ff_00ff).wrapping_add(a >> 8 & 0x00ff_00ff); a.wrapping_add(a >> 16) & 0xffff })
    }
}
