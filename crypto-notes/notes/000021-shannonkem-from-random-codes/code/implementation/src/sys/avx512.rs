//! The vector operations on AVX-512 and on AVX2.
//!
//! SAFETY, for the whole file: `Avx512` and `Avx2` have private fields and are made only after the processor
//! reported the features, and a `Z`, `Y` or `Pair` is made only through them. Loads and stores go through slices cut to
//! a width that holds them, by unaligned instructions.
use super::keccak::wide;
use super::regs::{Half, Wide};
use crate::scheme::keccak::{keccak, sponge, Word, RATE};
use crate::scheme::lanes::Lanes;
use core::arch::asm;
use core::arch::x86_64::*;
use core::ops::{BitAnd, BitOr, BitXor};

macro_rules! has { ($($f:tt),*) => { $(is_x86_feature_detected!($f))&&* }; }

#[derive(Clone, Copy)]
pub(crate) struct Avx2(());
impl Avx2 {
    pub(super) fn new() -> Option<Self> {
        has!("avx2", "bmi1", "bmi2", "popcnt").then_some(Avx2(()))
    }
}
#[derive(Clone, Copy)]
#[repr(transparent)]
struct Y(__m256i);
#[rustfmt::skip]
impl Word for Y {
    #[inline(always)] fn xor3(self, b: Y, c: Y) -> Y { Y(unsafe { _mm256_xor_si256(self.0, _mm256_xor_si256(b.0, c.0)) }) }
    #[inline(always)] fn chi(self, b: Y, c: Y) -> Y { Y(unsafe { _mm256_xor_si256(self.0, _mm256_andnot_si256(b.0, c.0)) }) }
    #[inline(always)] fn rol<const N: i32>(self) -> Y { Y(unsafe { _mm256_or_si256(_mm256_slli_epi64::<N>(self.0), _mm256_srl_epi64(self.0, _mm_cvtsi32_si128(64 - N))) }) }
    #[inline(always)] fn xor_const(self, c: u64) -> Y { Y(unsafe { _mm256_xor_si256(self.0, _mm256_set1_epi64x(c as i64)) }) }
}
#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct Pair(__m256i, __m256i);
macro_rules! both { ($($f:ident $i:ident;)*) => {$( #[inline(always)] fn $f(self, a: Pair, b: Pair) -> Pair { unsafe { Pair($i(a.0, b.0), $i(a.1, b.1)) } } )*}; }
macro_rules! halves { ($($x:ident),* => $e:expr) => { unsafe { Pair({ $(let $x = $x.0;)* $e }, { $(let $x = $x.1;)* $e }) } }; }
macro_rules! shifts { ($($f:ident $i:ident;)*) => {$( #[inline(always)] fn $f(self, a: Pair, n: u32) -> Pair { halves!(a => $i(a, _mm_cvtsi32_si128(n as i32))) } )*}; }
macro_rules! bits { ($($t:ident $f:ident $i:ident;)*) => {$(
    impl $t for Pair { type Output = Pair; #[inline(always)] fn $f(self, b: Pair) -> Pair { let a = self; halves!(a, b => $i(a, b)) } }
)*}; }
bits! { BitXor bitxor _mm256_xor_si256; BitAnd bitand _mm256_and_si256; BitOr bitor _mm256_or_si256; }
/// As `hide`.
#[target_feature(enable = "avx2")]
#[inline]
pub(super) fn veil(mut x: __m256i) -> __m256i {
    unsafe { asm!("/* {0} */", inout(ymm_reg) x, options(pure, nomem, nostack, preserves_flags)) };
    x
}
#[inline(always)]
fn sign(x: u32) -> u32 {
    let mut x = (x as i32 >> 31) as u32;
    unsafe { asm!("/* {0:e} */", inout(reg) x, options(pure, nomem, nostack, preserves_flags)) };
    x
}
#[rustfmt::skip]
impl Lanes for Avx2 {
    type V = Pair;
    type Reg = Half;
    #[inline(always)] fn reg(self) -> Half { Half(self) }
    #[inline(always)]
    fn run<R>(self, f: impl FnOnce() -> R) -> R {
        #[target_feature(enable = "avx2,bmi1,bmi2,popcnt")]
        #[inline(never)]
        fn go<R>(f: impl FnOnce() -> R) -> R { f() }
        unsafe { go(f) }
    }
    #[inline(always)] fn keccak8(self, s: &mut [Pair; 25]) {
        let s = unsafe { core::mem::transmute::<&mut [Pair; 25], &mut [Y; 50]>(s) };
        for h in 0..2 { self.run(#[inline(always)] || keccak::<_, 49>(s[h..].first_chunk_mut().unwrap())) }
    }
    const DRAW: usize = 1;
    #[inline(always)] fn keccak8_turned(self, s: &mut [[u64; 8]; 25], turn: usize) {
        assert!(turn == 0);
        self.keccak8(unsafe { s.align_to_mut().1 }.try_into().unwrap())
    }
    #[inline(always)] fn cells(self, x: [Pair; 8]) -> [Pair; 8] {
        let (mut a, mut o) = ([[[0; 8]]; 8], x);
        for i in 0..8 { self.st64(&mut a[i][0], 0, x[i]) }
        for i in 0..8 { o[i] = self.tall(self.byte_cells(&a, 0, i / 2 % 2)[i / 4 * 2 + i % 2]) }
        o
    }
    /// Three layers of swaps make bytes of one column and eight rows.
    #[inline(always)] fn byte_cells<const N: usize>(self, a: &[[[u64; 8]; N]; 8], c: usize, h: usize) -> [Pair; 4] {
        unsafe {
            let mut x = [_mm256_setzero_si256(); 8];
            for g in 0..8 { x[g] = _mm256_loadu_si256(a[g][c][4 * h..4 * h + 4].as_ptr().cast()) }
            macro_rules! layer { ($m:literal $d:literal: $($i:literal)*) => {$(
                let t = _mm256_and_si256(_mm256_xor_si256(_mm256_srli_epi64::<$d>(x[$i]), x[$i + $d]), _mm256_set1_epi8($m));
                (x[$i], x[$i + $d]) = (_mm256_xor_si256(x[$i], _mm256_slli_epi64::<$d>(t)), _mm256_xor_si256(x[$i + $d], t));
            )*}; }
            layer!(0x55 1: 0 2 4 6);
            layer!(0x33 2: 0 1 4 5);
            layer!(0x0f 4: 0 1 2 3);
            macro_rules! join { ($($i:literal)*) => { [$(Pair(_mm256_unpacklo_epi64(x[$i], x[$i + 1]), _mm256_unpackhi_epi64(x[$i], x[$i + 1]))),*] }; }
            join!(0 2 4 6)
        }
    }
    #[inline(always)] fn tall(self, a: Pair) -> Pair {
        unsafe {
            let a = Pair(_mm256_unpacklo_epi8(a.0, a.1), _mm256_unpackhi_epi8(a.0, a.1)).cross();
            Pair(_mm256_unpacklo_epi16(a.0, a.1), _mm256_unpackhi_epi16(a.0, a.1)).cross()
        }
    }
    #[inline(always)] fn shuffle(self, acc: Pair, a: Pair, by: &[u8; 16]) -> Pair {
        let by = unsafe { veil(_mm256_broadcastsi128_si256(_mm_loadu_si128(by.as_ptr().cast()))) };
        halves!(acc, a => veil(_mm256_xor_si256(acc, _mm256_shuffle_epi8(a, by))))
    }
    #[inline(always)] fn draw_or_zero(self, m: u16, q: Pair, a: Pair, b: Pair) -> Pair {
        macro_rules! pick { ($a:ident) => { self.sel(self.bit(q, 3), halves!(q => _mm256_permutevar8x32_epi32($a.0, q)), halves!(q => _mm256_permutevar8x32_epi32($a.1, q))) }; }
        self.blend(m, self.zero(), self.sel(self.bit(q, 4), pick!(a), pick!(b)))
    }
    fn sponge(self, s: &mut [u64; 25], input: &[[u8; RATE]], out: &mut [[u8; RATE]]) { sponge(|s| self.run(#[inline(always)] || keccak(s)), s, input, out) }
    #[inline(always)] fn neg(self, x: u32) -> u32 { sign(x) }
    #[inline(always)] fn ld64(self, p: &[u64], at: usize) -> Pair { unsafe { p[at..at + 8].as_ptr().cast::<Pair>().read_unaligned() } }
    #[inline(always)] fn st64(self, p: &mut [u64], at: usize, x: Pair) { unsafe { p[at..at + 8].as_mut_ptr().cast::<Pair>().write_unaligned(x) } }
    #[inline(always)] fn ld32(self, p: &[u32], at: usize) -> Pair { unsafe { p[at..at + 16].as_ptr().cast::<Pair>().read_unaligned() } }
    #[inline(always)] fn st32(self, p: &mut [u32], at: usize, x: Pair) { unsafe { p[at..at + 16].as_mut_ptr().cast::<Pair>().write_unaligned(x) } }
    #[inline(always)] fn widen(self, p: &[u32], at: usize) -> Pair {
        unsafe { let [a, b]: [__m128i; 2] = p[at..at + 8].as_ptr().cast::<[__m128i; 2]>().read_unaligned(); Pair(_mm256_cvtepu32_epi64(a), _mm256_cvtepu32_epi64(b)) }
    }
    #[inline(always)] fn splat64(self, x: u64) -> Pair { halves!(=> _mm256_set1_epi64x(x as i64)) }
    #[inline(always)] fn splat32(self, x: u32) -> Pair { halves!(=> _mm256_set1_epi32(x as i32)) }
    #[inline(always)] fn xor_and(self, a: Pair, b: Pair, c: Pair) -> Pair { a ^ (b & c) }
    #[inline(always)] fn sel(self, m: Pair, a: Pair, b: Pair) -> Pair { a ^ ((a ^ b) & m) }
    both! { sub64 _mm256_sub_epi64; add32 _mm256_add_epi32; sub32 _mm256_sub_epi32; }
    shifts! { shl64 _mm256_sll_epi64; shr64 _mm256_srl_epi64; shl32 _mm256_sll_epi32; shr32 _mm256_srl_epi32; }
    #[inline(always)] fn rol64<const N: i32>(self, a: Pair) -> Pair { Pair(Y(a.0).rol::<N>().0, Y(a.1).rol::<N>().0) }
    #[inline(always)] fn neg64(self, a: Pair) -> Pair { halves!(a => veil(_mm256_cmpgt_epi64(_mm256_setzero_si256(), a))) }
    #[inline(always)] fn bit(self, a: Pair, b: u32) -> Pair { let a = self.shl32(a, 31 - b); halves!(a => veil(_mm256_srai_epi32::<31>(a))) }
    #[inline(always)] fn test(self, a: Pair, b: u32) -> u16 {
        let a = self.shl32(a, 31 - b);
        unsafe { (_mm256_movemask_ps(_mm256_castsi256_ps(a.0)) | _mm256_movemask_ps(_mm256_castsi256_ps(a.1)) << 8) as u16 }
    }
    #[inline(always)] fn blend(self, m: u16, a: Pair, b: Pair) -> Pair {
        let bit = self.ld32(&[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768], 0);
        let m = halves!(=> _mm256_set1_epi16(m as i16)) & bit;
        self.sel(halves!(m, bit => veil(_mm256_cmpeq_epi32(m, bit))), a, b)
    }
    #[inline(always)] fn slide<const N: i32>(self, a: Pair, b: Pair) -> Pair {
        let (low, high) = if N < 8 { (a, Pair(a.1, b.0)) } else { (Pair(a.1, b.0), b) };
        let mid = halves!(low, high => _mm256_permute2x128_si256::<0x21>(low, high));
        let (low, high) = if N % 8 < 4 { (low, mid) } else { (mid, high) };
        halves!(low, high => match N % 4 { 0 => low, 1 => _mm256_alignr_epi8::<4>(high, low), 2 => _mm256_alignr_epi8::<8>(high, low), _ => _mm256_alignr_epi8::<12>(high, low) })
    }
    #[inline(always)] fn ones8(self, a: Pair) -> Pair {
        let (t, low) = (unsafe { _mm256_broadcastsi128_si256(_mm_set_epi32(0x04030302, 0x03020201, 0x03020201, 0x02010100)) }, self.splat32(0x0f0f_0f0f));
        let (a, b) = (a & low, self.shr32(a, 4) & low);
        halves!(a, b => _mm256_add_epi8(_mm256_shuffle_epi8(t, a), _mm256_shuffle_epi8(t, b)))
    }
    #[inline(always)] fn sum8(self, a: Pair) -> Pair { halves!(a => _mm256_madd_epi16(_mm256_maddubs_epi16(a, _mm256_set1_epi8(1)), _mm256_set1_epi16(1))) }
}
impl Pair {
    /// Swaps the second and third quarters.
    #[inline(always)]
    fn cross(self) -> Pair {
        unsafe { Pair(_mm256_permute2x128_si256::<0x20>(self.0, self.1), _mm256_permute2x128_si256::<0x31>(self.0, self.1)) }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Avx512(());
impl Avx512 {
    pub(super) fn new() -> Option<Self> {
        has!("avx512f", "avx512bw", "avx512dq", "avx512vl", "avx2", "bmi1", "bmi2", "popcnt").then_some(Avx512(()))
    }
}
#[derive(Clone, Copy)]
#[repr(transparent)]
pub(crate) struct Z(__m512i);

/// The same value, in a register, with its origin hidden from the optimiser. Masks pass through here so that they
/// stay data, and so do the operands of a blend, so that it never becomes a masked load or store.
#[target_feature(enable = "avx512f")]
#[inline]
pub(super) fn hide(mut x: __m512i) -> __m512i {
    unsafe { asm!("/* {0} */", inout(zmm_reg) x, options(pure, nomem, nostack, preserves_flags)) };
    x
}

/// Zeroes the vector, mask and scratch integer registers.
pub(super) fn clear_registers() {
    #[target_feature(enable = "avx512f,avx512bw")]
    fn wide() {
        unsafe {
            asm!(
                ".irp n,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
                "vpxord zmm\\n,zmm\\n,zmm\\n",
                ".endr",
                ".irp n,0,1,2,3,4,5,6,7",
                "kxorq k\\n,k\\n,k\\n",
                ".endr",
                clobber_abi("sysv64"),
                options(nomem, nostack)
            )
        }
    }
    unsafe {
        if has!("avx512f", "avx512bw") {
            wide()
        }
        if has!("avx") {
            asm!("vzeroall", clobber_abi("sysv64"), options(nomem, nostack))
        } else {
            asm!(
                ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15",
                "pxor xmm\\n,xmm\\n",
                ".endr",
                clobber_abi("sysv64"),
                options(nomem, nostack)
            )
        }
        asm!(".irp r,eax,ecx,edx,esi,edi,r8d,r9d,r10d,r11d", "xor \\r,\\r", ".endr", clobber_abi("sysv64"), options(nomem, nostack))
    }
}

macro_rules! op {
    ($t:ident, $f:ident, $i:ident) => {
        impl $t for Z {
            type Output = Z;
            #[inline(always)]
            fn $f(self, b: Z) -> Z {
                Z(unsafe { $i(self.0, b.0) })
            }
        }
    };
}
op!(BitXor, bitxor, _mm512_xor_si512);
op!(BitAnd, bitand, _mm512_and_si512);
op!(BitOr, bitor, _mm512_or_si512);

macro_rules! two { ($($f:ident $i:ident;)*) => {$( #[inline(always)] fn $f(self, a: Z, b: Z) -> Z { Z(unsafe { $i(a.0, b.0) }) } )*}; }
macro_rules! shift { ($($f:ident $i:ident;)*) => {$( #[inline(always)] fn $f(self, a: Z, n: u32) -> Z { Z(unsafe { $i(a.0, _mm_cvtsi32_si128(n as i32)) }) } )*}; }

#[rustfmt::skip]
impl Lanes for Avx512 {
    type V = Z;
    type Reg = Wide;
    #[inline(always)] fn reg(self) -> Wide { Wide(self) }
    #[inline(always)]
    fn run<R>(self, f: impl FnOnce() -> R) -> R {
        #[target_feature(enable = "avx512f,avx512bw,avx512dq,avx512vl,avx2,bmi1,bmi2,popcnt")]
        #[inline(never)]
        fn go<R>(f: impl FnOnce() -> R) -> R { f() }
        unsafe { go(f) }
    }
    #[inline(always)] fn keccak8(self, s: &mut [Z; 25]) { unsafe { wide(s.as_mut_ptr().cast(), 0) } }
    #[inline(always)] fn keccak8_turned(self, s: &mut [[u64; 8]; 25], turn: usize) { unsafe { wide(s.as_mut_ptr().cast(), turn) } }
    const DRAW: usize = 4;
    #[inline(always)] fn xor3(self, a: Z, b: Z, c: Z) -> Z { Z(unsafe { _mm512_ternarylogic_epi64::<0x96>(a.0, b.0, c.0) }) }
    /// Three layers of choices and a turn make bytes of one column and eight rows; two shuffles join four of them.
    #[inline(always)] fn cells(self, x: [Z; 8]) -> [Z; 8] {
        macro_rules! layer { ($x:ident, $m:literal, $d:literal) => { layer!($x, $m, $d: 0 1 2 3 4 5 6 7) };
            ($x:ident, $m:literal, $d:literal: $($i:literal)*) => { let $x = [$(self.sel(self.splat32($m), $x[$i], $x[($i + $d) % 8])),*]; }; }
        layer!(x, 0xaaaa_aaaa, 1);
        layer!(x, 0xcccc_cccc, 2);
        layer!(x, 0xf0f0_f0f0, 4);
        let x = [x[0], self.rol64::<63>(x[7]), self.rol64::<62>(x[6]), self.rol64::<61>(x[5]), self.rol64::<60>(x[4]), self.rol64::<59>(x[3]), self.rol64::<58>(x[2]), self.rol64::<57>(x[1])];
        let p = self.ld32(&[0, 2, 4, 6, 1, 3, 5, 7, 16, 18, 20, 22, 17, 19, 21, 23], 0);
        unsafe {
            let (p, b) = ([hide(p.0), hide((p | self.splat32(8)).0)], hide(_mm512_set4_epi32(0x0f0b0703, 0x0e0a0602, 0x0d090501, 0x0c080400)));
            macro_rules! join { ($($c:literal $h:literal),*) => { [$(Z(_mm512_shuffle_epi8(_mm512_permutex2var_epi32(x[$c].0, p[$h], x[$c + 1].0), b))),*] }; }
            join!(0 0, 2 0, 0 1, 2 1, 4 0, 6 0, 4 1, 6 1)
        }
    }
    #[inline(always)] fn tops(self, a: Z) -> u16 {
        #[target_feature(enable = "avx512f,avx512dq")]
        #[inline]
        fn tops(a: __m512i) -> u16 { let m; unsafe { asm!("vpmovd2m {}, {}", out(kreg) m, in(zmm_reg) a, options(pure, nomem, nostack, preserves_flags)) }; m }
        unsafe { tops(a.0) }
    }
    #[inline(always)] fn draw(self, m: u16, q: Z, a: Z, b: Z) -> Z { Z(unsafe { hide(_mm512_mask2_permutex2var_epi32(hide(a.0), hide(q.0), m, hide(b.0))) }) }
    #[inline(always)] fn draw_or_zero(self, m: u16, q: Z, a: Z, b: Z) -> Z { Z(unsafe { hide(_mm512_maskz_permutex2var_epi32(m, hide(a.0), hide(q.0), hide(b.0))) }) }
    #[inline(always)] fn fold8(self, x: &[Z; 8]) -> Z {
        macro_rules! near { ($i:literal) => { Z(_mm512_unpacklo_epi64(x[$i].0, x[$i + 1].0)) ^ Z(_mm512_unpackhi_epi64(x[$i].0, x[$i + 1].0)) }; }
        macro_rules! far { ($a:expr, $b:expr) => {{ let (a, b) = ($a, $b); Z(_mm512_shuffle_i64x2::<0x88>(a.0, b.0)) ^ Z(_mm512_shuffle_i64x2::<0xdd>(a.0, b.0)) }}; }
        unsafe { far!(far!(near!(0), near!(2)), far!(near!(4), near!(6))) }
    }
    fn sponge(self, s: &mut [u64; 25], input: &[[u8; RATE]], out: &mut [[u8; RATE]]) { unsafe { super::keccak::sponge(s, input, out) } }
    #[inline(always)] fn neg(self, x: u32) -> u32 { sign(x) }
    #[inline(always)] fn ld64(self, p: &[u64], at: usize) -> Z { Z(unsafe { _mm512_loadu_si512(p[at..at + 8].as_ptr().cast()) }) }
    #[inline(always)] fn st64(self, p: &mut [u64], at: usize, x: Z) { unsafe { _mm512_storeu_si512(p[at..at + 8].as_mut_ptr().cast(), x.0) } }
    #[inline(always)] fn ld32(self, p: &[u32], at: usize) -> Z { Z(unsafe { _mm512_loadu_si512(p[at..at + 16].as_ptr().cast()) }) }
    #[inline(always)] fn st32(self, p: &mut [u32], at: usize, x: Z) { unsafe { _mm512_storeu_si512(p[at..at + 16].as_mut_ptr().cast(), x.0) } }
    #[inline(always)] fn widen(self, p: &[u32], at: usize) -> Z { Z(unsafe { _mm512_cvtepu32_epi64(_mm256_loadu_si256(p[at..at + 8].as_ptr().cast())) }) }
    #[inline(always)] fn splat64(self, x: u64) -> Z { Z(unsafe { _mm512_set1_epi64(x as i64) }) }
    #[inline(always)] fn splat32(self, x: u32) -> Z { Z(unsafe { _mm512_set1_epi32(x as i32) }) }
    #[inline(always)] fn xor_and(self, a: Z, b: Z, c: Z) -> Z { Z(unsafe { _mm512_ternarylogic_epi64::<0x78>(a.0, b.0, c.0) }) }
    #[inline(always)] fn sel(self, m: Z, a: Z, b: Z) -> Z { Z(unsafe { _mm512_ternarylogic_epi64::<0xd8>(a.0, b.0, m.0) }) }
    two! { sub64 _mm512_sub_epi64; add32 _mm512_add_epi32; sub32 _mm512_sub_epi32; }
    shift! { shl64 _mm512_sll_epi64; shr64 _mm512_srl_epi64; shl32 _mm512_sll_epi32; shr32 _mm512_srl_epi32; }
    #[inline(always)] fn rol64<const N: i32>(self, a: Z) -> Z { Z(unsafe { _mm512_rol_epi64::<N>(a.0) }) }
    #[inline(always)] fn neg64(self, a: Z) -> Z { Z(unsafe { hide(_mm512_srai_epi64::<63>(a.0)) }) }
    #[inline(always)] fn bit(self, a: Z, b: u32) -> Z { Z(unsafe { hide(_mm512_srai_epi32::<31>(self.shl32(a, 31 - b).0)) }) }
    #[inline(always)] fn test(self, a: Z, b: u32) -> u16 { unsafe { _mm512_test_epi32_mask(a.0, _mm512_set1_epi32(1 << b)) } }
    #[inline(always)] fn blend(self, m: u16, a: Z, b: Z) -> Z { Z(unsafe { hide(_mm512_mask_blend_epi32(m, hide(a.0), hide(b.0))) }) }
    #[inline(always)] fn slide<const N: i32>(self, a: Z, b: Z) -> Z { Z(unsafe { _mm512_alignr_epi32::<N>(b.0, a.0) }) }
    #[inline(always)] fn ones8(self, a: Z) -> Z {
        let low = self.splat32(0x0f0f_0f0f);
        Z(unsafe {
            let t = _mm512_set4_epi32(0x04030302, 0x03020201, 0x03020201, 0x02010100);
            _mm512_add_epi32(_mm512_shuffle_epi8(t, (a & low).0), _mm512_shuffle_epi8(t, (self.shr32(a, 4) & low).0))
        })
    }
    #[inline(always)] fn sum8(self, a: Z) -> Z { Z(unsafe { _mm512_madd_epi16(_mm512_maddubs_epi16(a.0, _mm512_set1_epi8(1)), _mm512_set1_epi16(1)) }) }
}
