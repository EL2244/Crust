//! Code for AVX2 and AVX-512.
use core::arch::{asm, x86_64::*};
use core::mem::transmute;

macro_rules! has { ($($f:tt),*) => { $(is_x86_feature_detected!($f))&&* }; }
pub(super) fn has_avx2() -> bool {
    has!("avx2", "bmi1", "bmi2")
}
pub(super) fn has_avx512() -> bool {
    has!("avx512f", "avx512bw", "avx512vl", "avx2", "fma", "f16c")
}

#[target_feature(enable = "avx2,bmi1,bmi2")]
pub(super) fn with_avx2<R>(f: impl FnOnce() -> R) -> R {
    f()
}
#[target_feature(enable = "avx512f,avx512bw,avx512vl")]
pub(super) fn with_avx512<R>(f: impl FnOnce() -> R) -> R {
    f()
}
#[target_feature(enable = "avx2,bmi1,bmi2")]
pub(super) fn permute_avx2<const N: usize>(s: &mut [[u64; N]; 25]) {
    crate::scheme::keccak::permute(s)
}

macro_rules! dots {
    ($name:ident, $features:literal, $vector:ty, $lanes:literal, $zero:ident, $multiply:ident, $add:ident) => {
        #[target_feature(enable = $features)]
        pub(super) fn $name(a: [&[i16]; 4], b: [&[i16]; 2]) -> [[i32; 4]; 2] {
            #[inline(always)]
            fn cut(x: &[i16], len: usize) -> &[[i16; $lanes]] {
                assert!(x.len() == len * $lanes);
                &x.as_chunks().0[..len]
            }
            let len = a[0].len() / $lanes;
            let (a, b) = ([cut(a[0], len), cut(a[1], len), cut(a[2], len), cut(a[3], len)], [cut(b[0], len), cut(b[1], len)]);
            let (mut sums, mut out) = ([$zero(); 8], [[0; 4]; 2]);
            for at in 0..len {
                for i in 0..8 {
                    // SAFETY, here and below: arrays of integers and vectors of the same size.
                    let [x, y] = unsafe { transmute::<[[i16; $lanes]; 2], [$vector; 2]>([a[i % 4][at], b[i / 4][at]]) };
                    sums[i] = $add(sums[i], $multiply(x, y));
                }
            }
            for i in 0..8 {
                out[i / 4][i % 4] = unsafe { transmute::<$vector, [i32; $lanes / 2]>(sums[i]) }.iter().sum();
            }
            out
        }
    };
}
dots!(dots_avx2, "avx2", __m256i, 16, _mm256_setzero_si256, _mm256_madd_epi16, _mm256_add_epi32);
dots!(dots_avx512, "avx512f,avx512bw", __m512i, 32, _mm512_setzero_si512, _mm512_madd_epi16, _mm512_add_epi32);

/// Zeroes the vector, mask and scratch integer registers.
pub(super) fn clear_registers() {
    macro_rules! each { ($($line:literal),*) => { asm!($($line,)* clobber_abi("sysv64"), options(nomem, nostack)) }; }
    #[target_feature(enable = "avx512f,avx512bw")]
    fn wide() {
        // SAFETY, here and below: only registers that are declared as changed are written, after a check of the features.
        unsafe {
            each!(r".irp n,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31; vpxord zmm\n,zmm\n,zmm\n; .endr");
            each!(r".irp n,0,1,2,3,4,5,6,7; kxorq k\n,k\n,k\n; .endr")
        }
    }
    unsafe {
        if has!("avx512f", "avx512bw") {
            wide()
        }
        if has!("avx") {
            each!("vzeroall")
        } else {
            each!(r".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15; pxor xmm\n,xmm\n; .endr")
        }
        each!(r".irp r,eax,ecx,edx,esi,edi,r8d,r9d,r10d,r11d; xor \r,\r; .endr")
    }
}
