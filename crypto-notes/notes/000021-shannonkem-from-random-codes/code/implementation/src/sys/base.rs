//! Operations on narrow lanes that every x86-64 processor has (SSE2).
use core::arch::x86_64::{_mm_add_epi8 as add_u8, _mm_cmpgt_epi8 as over_i8, _mm_min_epi16 as min_u15};
use core::{arch::asm, mem::transmute};

macro_rules! two { ($($f:ident $i:ident;)*) => {$(
    #[inline(always)]
    pub(crate) fn $f(a: [u32; 8], b: [u32; 8]) -> [u32; 8] {
        // SAFETY: the instructions are in the base set of the target, the assembly is empty, and all types are plain bits of equal size.
        unsafe {
            let (a, b): ([_; 2], [_; 2]) = (transmute(a), transmute(b));
            let (mut x, mut y) = ($i(a[0], b[0]), $i(a[1], b[1]));
            // all lanes count as used, so the compiler cannot fall back on a choice between two numbers
            asm!("/* {0} {1} */", inout(xmm_reg) x, inout(xmm_reg) y, options(pure, nomem, nostack, preserves_flags));
            transmute([x, y])
        }
    }
)*}; }
two! { min16 min_u15; add8 add_u8; over8 over_i8; }

/// Look-ups of bytes in registers, with SSSE3.
#[derive(Clone, Copy)]
pub(crate) struct Shuffle(());
impl Shuffle {
    pub(crate) fn new() -> Option<Self> {
        is_x86_feature_detected!("ssse3").then_some(Shuffle(()))
    }
    /// As `Reg::look128`.
    #[inline(always)]
    pub(crate) fn look(self, t: &[u32; 32], parts: [[u32; 8]; 8]) -> [u32; 8] {
        use core::arch::x86_64::*;
        // SAFETY: as above; the processor reported the instruction.
        unsafe {
            let (t, q, mut o): ([__m128i; 8], [[__m128i; 2]; 8], _) = (transmute(*t), transmute(parts), [_mm_setzero_si128(); 2]);
            for j in 0..16 {
                let mut x = t[j % 8];
                asm!("pshufb {}, {}", inout(xmm_reg) x, in(xmm_reg) q[j % 8][j / 8], options(pure, nomem, nostack, preserves_flags));
                o[j / 8] = _mm_xor_si128(o[j / 8], x);
            }
            transmute(o)
        }
    }
    /// As `Reg::shuffle`.
    #[inline(always)]
    pub(crate) fn one(self, t: &[u32; 4], q: [u32; 8]) -> [u32; 8] {
        use core::arch::x86_64::__m128i;
        // SAFETY: as above.
        unsafe {
            let ([mut x, mut y], q): ([__m128i; 2], [__m128i; 2]) = (transmute([*t; 2]), transmute(q));
            asm!("pshufb {}, {}", "pshufb {}, {}", inout(xmm_reg) x, in(xmm_reg) q[0], inout(xmm_reg) y, in(xmm_reg) q[1], options(pure, nomem, nostack, preserves_flags));
            transmute([x, y])
        }
    }
}
