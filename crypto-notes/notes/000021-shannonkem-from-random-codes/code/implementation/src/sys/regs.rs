//! The operations on one register, on AVX-512 and on AVX2.
//!
//! SAFETY, for the whole file: as in avx512.rs; `Wide` and `Half` each hold a value that is made only after detection.
use super::avx512::{hide, veil, Avx2, Avx512};
use crate::scheme::reg::Reg;
use core::arch::x86_64::*;
use core::ops::{BitAnd, BitOr, BitXor};

#[derive(Clone, Copy)]
pub(crate) struct Wide(pub(super) Avx512);
#[derive(Clone, Copy)]
pub(crate) struct Half(pub(super) Avx2);
#[derive(Clone, Copy)]
pub(crate) struct Z(__m512i);
#[derive(Clone, Copy)]
pub(crate) struct Y(__m256i);
macro_rules! bits { ($($r:ident $t:ident $f:ident $i:ident;)*) => {$(
    impl $t for $r { type Output = $r; #[inline(always)] fn $f(self, b: $r) -> $r { $r(unsafe { $i(self.0, b.0) }) } }
)*}; }
bits! {
    Z BitXor bitxor _mm512_xor_si512; Z BitAnd bitand _mm512_and_si512; Z BitOr bitor _mm512_or_si512;
    Y BitXor bitxor _mm256_xor_si256; Y BitAnd bitand _mm256_and_si256; Y BitOr bitor _mm256_or_si256;
}
macro_rules! two { ($r:ident: $($f:ident $i:ident;)*) => {$( #[inline(always)] fn $f(self, a: $r, b: $r) -> $r { $r(unsafe { $i(a.0, b.0) }) } )*}; }
macro_rules! three { ($($f:ident $n:literal;)*) => {$( #[inline(always)] fn $f(self, a: Z, b: Z, c: Z) -> Z { Z(unsafe { _mm512_ternarylogic_epi32::<$n>(a.0, b.0, c.0) }) } )*}; }
macro_rules! shifts { ($r:ident: $($f:ident $i:ident;)*) => {$( #[inline(always)] fn $f(self, a: $r, n: usize) -> $r { $r(unsafe { $i(a.0, self.all(n as u32).0) }) } )*}; }
macro_rules! covers { ($($f:ident $t:ty;)*) => {$(
    /// As `hide`, for a mask register.
    #[target_feature(enable = "avx512f,avx512bw")]
    #[inline]
    fn $f(mut k: $t) -> $t {
        unsafe { core::arch::asm!("/* {0} */", inout(kreg) k, options(pure, nomem, nostack, preserves_flags)) };
        k
    }
)*}; }
covers! { cover __mmask16; cover8 __mmask64; }
/// `b` where bit `bit` of `q` is set, else `a`
#[inline(always)]
fn by_bit(q: Z, bit: usize, a: Z, b: Z) -> Z {
    Z(unsafe {
        hide(_mm512_mask_blend_epi32(
            cover(if bit == 31 { _mm512_movepi32_mask(q.0) } else { _mm512_test_epi32_mask(q.0, _mm512_set1_epi32(1 << bit)) }),
            hide(a.0),
            hide(b.0),
        ))
    })
}
macro_rules! steps {
    ($r:ident) => {
        #[inline(always)]
        fn look128(self, t: &[u32], q: &[$r; 8]) -> $r {
            let mut o = self.all(0);
            for j in 0..8 {
                o = o ^ self.shuffle(&t[4 * j..], q[j])
            }
            o
        }
    };
}
/// Layers that mix registers d apart. The first two leave registers 1 and 2 of every four in each other's place.
macro_rules! mix { ($x:ident $r:ident $n:literal: $($d:literal $lo:expr, $hi:expr;)*) => {{
    $(for j in 0..$n / 2 { let i = j / $d * 2 * $d + j % $d; ($x[i], $x[i + $d]) = unsafe { ($r($lo($x[i].0, $x[i + $d].0)), $r($hi($x[i].0, $x[i + $d].0))) } })*
    for j in 0..$n / 4 { $x.swap(4 * j + 1, 4 * j + 2) }
    $x
}}; }

#[rustfmt::skip]
impl Reg for Wide {
    type R = Z;
    const N: usize = 16;
    #[inline(always)] fn bytes(self) -> bool { true }
    #[inline(always)] fn unzip(self, a: Z, b: Z) -> (Z, Z) {
        let even = self.shl(self.iota(0), 1);
        unsafe { (Z(_mm512_permutex2var_epi32(a.0, even.0, b.0)), Z(_mm512_permutex2var_epi32(a.0, (even | self.all(1)).0, b.0))) }
    }
    #[inline(always)] fn ld(self, p: &[u32], at: usize) -> Z { Z(unsafe { _mm512_loadu_si512(p[at..at + 16].as_ptr().cast()) }) }
    #[inline(always)] fn st(self, p: &mut [u32], at: usize, x: Z) { unsafe { _mm512_storeu_si512(p[at..at + 16].as_mut_ptr().cast(), x.0) } }
    #[inline(always)] fn st64(self, p: &mut [u64], at: usize, x: Z) { unsafe { _mm512_storeu_si512(p[at..at + 8].as_mut_ptr().cast(), x.0) } }
    #[inline(always)] fn ld8(self, p: &[u8], at: usize) -> Z { Z(unsafe { _mm512_loadu_si512(p[at..at + 64].as_ptr().cast()) }) }
    #[inline(always)] fn flip(self, mut x: [Z; 16]) -> [Z; 16] {
        mix!(x Z 16: 1 _mm512_unpacklo_epi32, _mm512_unpackhi_epi32; 2 _mm512_unpacklo_epi64, _mm512_unpackhi_epi64;
            4 _mm512_shuffle_i64x2::<0x88>, _mm512_shuffle_i64x2::<0xdd>; 8 _mm512_shuffle_i64x2::<0x88>, _mm512_shuffle_i64x2::<0xdd>;)
    }
    #[inline(always)] fn trade(self, a: [Z; 2], b: [Z; 2], bit: usize) -> ([Z; 2], [Z; 2]) {
        let q = a[0] | b[0];
        ([by_bit(q, bit, a[0], b[0]), by_bit(q, bit, a[1], b[1])], [by_bit(q, bit, b[0], a[0]), by_bit(q, bit, b[1], a[1])])
    }
    #[inline(always)] fn all(self, x: u32) -> Z { Z(unsafe { _mm512_set1_epi32(x as i32) }) }
    two! { Z: add8 _mm512_add_epi8; add _mm512_add_epi32; sub _mm512_sub_epi32; min16 _mm512_min_epu16; }
    three! { xor3 0x96; xor_and 0x78; sel 0xac; }
    shifts! { Z: shl _mm512_sllv_epi32; shr _mm512_srlv_epi32; }
    #[inline(always)] fn neg(self, a: Z) -> Z { Z(unsafe { hide(_mm512_srai_epi32::<31>(a.0)) }) }
    #[inline(always)] fn same(self, a: Z, b: Z) -> Z { Z(unsafe { hide(_mm512_movm_epi32(_mm512_cmpeq_epi32_mask(hide(a.0), b.0))) }) }
    #[inline(always)] fn order(self, a: Z, b: Z) -> (Z, Z) { let x = Z(unsafe { _mm512_min_epu32(a.0, b.0) }); (x, self.xor3(a, b, x)) }
    #[inline(always)] fn turn(self, a: Z, n: usize) -> Z { Z(unsafe { _mm512_permutexvar_epi32(self.iota(n).0, a.0) }) }
    #[inline(always)] fn cross(self, a: Z, n: usize) -> Z { Z(unsafe { _mm512_permutexvar_epi32((self.iota(0) ^ self.all(n as u32)).0, a.0) }) }
    #[inline(always)] fn odd8(self, a: Z) -> Z { Z(unsafe { _mm512_srli_epi16::<8>(a.0) }) }
    steps!(Z);
    #[inline(always)] fn shuffle(self, t: &[u32], q: Z) -> Z { Z(unsafe { _mm512_shuffle_epi8(_mm512_broadcast_i32x4(_mm_loadu_si128(t[..4].as_ptr().cast())), q.0) }) }
    #[inline(always)] fn if_bit8(self, q: Z, bit: usize, a: Z) -> Z { Z(unsafe { hide(_mm512_maskz_mov_epi8(cover8(_mm512_test_epi8_mask(q.0, _mm512_set1_epi8(1 << bit))), hide(a.0))) }) }
    #[inline(always)] fn by_sign8(self, q: Z, a: Z, b: Z) -> Z { Z(unsafe { hide(_mm512_mask_blend_epi8(_mm512_movepi8_mask(q.0), hide(a.0), hide(b.0))) }) }
}
#[rustfmt::skip]
impl Reg for Half {
    type R = Y;
    const N: usize = 8;
    #[inline(always)] fn bytes(self) -> bool { true }
    #[inline(always)] fn unzip(self, a: Y, b: Y) -> (Y, Y) {
        macro_rules! half { ($m:literal) => { Y(unsafe { _mm256_permute4x64_epi64::<0xd8>(_mm256_castps_si256(_mm256_shuffle_ps::<$m>(_mm256_castsi256_ps(a.0), _mm256_castsi256_ps(b.0)))) }) }; }
        (half!(0x88), half!(0xdd))
    }
    #[inline(always)] fn ld(self, p: &[u32], at: usize) -> Y { Y(unsafe { _mm256_loadu_si256(p[at..at + 8].as_ptr().cast()) }) }
    #[inline(always)] fn st(self, p: &mut [u32], at: usize, x: Y) { unsafe { _mm256_storeu_si256(p[at..at + 8].as_mut_ptr().cast(), x.0) } }
    #[inline(always)] fn st64(self, p: &mut [u64], at: usize, x: Y) { unsafe { _mm256_storeu_si256(p[at..at + 4].as_mut_ptr().cast(), x.0) } }
    #[inline(always)] fn ld8(self, p: &[u8], at: usize) -> Y { Y(unsafe { _mm256_loadu_si256(p[at..at + 32].as_ptr().cast()) }) }
    #[inline(always)] fn flip(self, mut x: [Y; 16]) -> [Y; 16] {
        mix!(x Y 8: 1 _mm256_unpacklo_epi32, _mm256_unpackhi_epi32; 2 _mm256_unpacklo_epi64, _mm256_unpackhi_epi64; 4 _mm256_permute2x128_si256::<0x20>, _mm256_permute2x128_si256::<0x31>;)
    }
    #[inline(always)] fn all(self, x: u32) -> Y { Y(unsafe { _mm256_set1_epi32(x as i32) }) }
    two! { Y: add8 _mm256_add_epi8; add _mm256_add_epi32; sub _mm256_sub_epi32; min16 _mm256_min_epu16; }
    shifts! { Y: shl _mm256_sllv_epi32; shr _mm256_srlv_epi32; }
    #[inline(always)] fn neg(self, a: Y) -> Y { Y(unsafe { veil(_mm256_srai_epi32::<31>(a.0)) }) }
    #[inline(always)] fn same(self, a: Y, b: Y) -> Y { Y(unsafe { veil(_mm256_cmpeq_epi32(veil(a.0), b.0)) }) }
    #[inline(always)] fn order(self, a: Y, b: Y) -> (Y, Y) { unsafe { (Y(_mm256_min_epu32(a.0, b.0)), Y(_mm256_max_epu32(a.0, b.0))) } }
    #[inline(always)] fn turn(self, a: Y, n: usize) -> Y { Y(unsafe { _mm256_permutevar8x32_epi32(a.0, self.iota(n).0) }) }
    #[inline(always)] fn cross(self, a: Y, n: usize) -> Y { Y(unsafe { _mm256_permutevar8x32_epi32(a.0, (self.iota(0) ^ self.all(n as u32)).0) }) }
    #[inline(always)] fn odd8(self, a: Y) -> Y { Y(unsafe { _mm256_srli_epi16::<8>(a.0) }) }
    steps!(Y);
    #[inline(always)] fn shuffle(self, t: &[u32], q: Y) -> Y { Y(unsafe { _mm256_shuffle_epi8(_mm256_broadcastsi128_si256(_mm_loadu_si128(t[..4].as_ptr().cast())), q.0) }) }
    #[inline(always)] fn if_bit8(self, q: Y, bit: usize, a: Y) -> Y { if bit < 7 { Y(unsafe { _mm256_sign_epi8(a.0, (q & self.all(0x0101_0101 << bit)).0) }) } else { self.by_sign8(q, self.all(0), a) } }
    #[inline(always)] fn by_sign8(self, q: Y, a: Y, b: Y) -> Y { Y(unsafe { veil(_mm256_blendv_epi8(a.0, b.0, veil(q.0))) }) }
}
