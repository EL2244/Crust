//! All unsafe code of the crate, and the system calls. Nothing here depends on the scheme.
use std::alloc::{GlobalAlloc, Layout, System};
use std::{fs::File, io::Read, sync::LazyLock};

/// Wipes every buffer when it is freed. Secrets are erased only if the program installs it as its global allocator.
pub struct WipingAllocator;
// SAFETY: every call goes to System with the same layout; the block is ours until it is handed back.
unsafe impl GlobalAlloc for WipingAllocator {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        System.alloc(l)
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        System.alloc_zeroed(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        p.write_bytes(0, l.size());
        System.dealloc(std::hint::black_box(p), l)
    }
}

extern "C" {
    fn prctl(option: i32, value: u64, ...) -> i32;
}
/// Switches core dumps off (Linux); false if that failed.
pub fn forbid_dumps() -> bool {
    const PR_SET_DUMPABLE: i32 = 4;
    // SAFETY: the call takes two numbers and touches no memory of ours.
    unsafe { prctl(PR_SET_DUMPABLE, 0) == 0 }
}

pub fn os_bytes(n: usize) -> Vec<u8> {
    static SOURCE: LazyLock<File> = LazyLock::new(|| File::open("/dev/urandom").unwrap());
    let mut b = vec![0; n];
    (&*SOURCE).read_exact(&mut b).unwrap();
    b
}

/// The identity function, opaque to the compiler. It keeps a selection by a mask from being compiled to a branch.
#[inline(always)]
pub fn hide(mut x: usize) -> usize {
    // SAFETY: the instruction list is empty.
    unsafe { std::arch::asm!("/* {0} */", inout(reg) x, options(pure, nomem, nostack, preserves_flags)) };
    x
}

/// A matrix of bytes: the buffer from its first entry on, and the stride between rows.
pub type Rows<'a> = (&'a [u8], usize);
pub use kernels::*;

#[cfg(not(all(target_feature = "avx512vnni", target_feature = "avx512bw", not(feature = "portable"))))]
mod kernels {
    /// x += c * y
    pub fn add_multiple(p: u8, x: &mut [u8], c: u8, y: &[u8]) {
        let f = crate::field::Field::new(p);
        x.iter_mut().zip(y).for_each(|(x, y)| *x = f.reduce(*x as u16 + c as u16 * *y as u16))
    }
    /// Adds a * b to out, or subtracts it, for sizes m x k and k x n.
    pub fn product(p: u8, minus: bool, (out, step): (&mut [u8], usize), a: super::Rows, b: super::Rows, [m, k, n]: [usize; 3]) {
        for (i, j) in (0..m).flat_map(|i| (0..k).map(move |j| (i, j))) {
            let c = a.0[i * a.1 + j];
            add_multiple(p, &mut out[i * step..][..n], if minus { p - c } else { c }, &b.0[j * b.1..][..n])
        }
    }
}
#[cfg(all(target_feature = "avx512vnni", target_feature = "avx512bw", not(feature = "portable")))]
mod kernels {
    use core::arch::x86_64::*;
    type V = __m512i;
    #[inline(always)]
    unsafe fn load(p: *const u8) -> V {
        _mm512_loadu_si512(p.cast())
    }
    #[inline(always)]
    unsafe fn store(p: *mut u8, v: V) {
        _mm512_storeu_si512(p.cast(), v)
    }
    #[inline(always)]
    fn mask(n: usize) -> u64 {
        if n >= 64 {
            !0
        } else {
            (1 << n) - 1
        }
    }
    #[inline(always)]
    unsafe fn turn4() -> V {
        _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15)
    }
    // Inline assembly, because the compiler generates slow code for these intrinsics.
    macro_rules! op { ($($n:ident $s:literal),*) => {$(
        #[inline(always)]
        unsafe fn $n(a: V, b: V) -> V {
            let o;
            core::arch::asm!(concat!($s, " {0},{1},{2}"), lateout(zmm_reg) o, in(zmm_reg) a, in(zmm_reg) b, options(pure, nomem, nostack));
            o
        }
    )*}; }
    op!(pack32 "vpackssdw", pack16 "vpacksswb", mix_low "vpunpcklbw", mix_high "vpunpckhbw", mul_high "vpmulhuw");

    #[inline(always)]
    unsafe fn mul_add(p: V, inverse: V, x: V, c: V, y: V) -> V {
        let t = _mm512_add_epi16(x, _mm512_mullo_epi16(c, y));
        let r = _mm512_sub_epi16(t, _mm512_mullo_epi16(mul_high(t, inverse), p));
        _mm512_min_epu16(r, _mm512_sub_epi16(r, p))
    }
    /// x += c * y
    pub fn add_multiple(p: u8, x: &mut [u8], c: u8, y: &[u8]) {
        let n = x.len().min(y.len());
        // SAFETY: loads and stores are masked to the slices.
        unsafe {
            let (pv, inverse, c, low) = (
                _mm512_set1_epi16(p as i16),
                _mm512_set1_epi16((65536 / p as u32) as i16),
                _mm512_set1_epi16(c as i16),
                _mm512_set1_epi16(255),
            );
            for t in (0..n).step_by(64) {
                let m = mask(n - t);
                let (a, b) = (_mm512_maskz_loadu_epi8(m, x.as_ptr().add(t).cast()), _mm512_maskz_loadu_epi8(m, y.as_ptr().add(t).cast()));
                let even = mul_add(pv, inverse, _mm512_and_si512(a, low), c, _mm512_and_si512(b, low));
                let odd = mul_add(pv, inverse, _mm512_srli_epi16(a, 8), c, _mm512_srli_epi16(b, 8));
                _mm512_mask_storeu_epi8(x.as_mut_ptr().add(t).cast(), m, _mm512_or_si512(even, _mm512_slli_epi16(odd, 8)));
            }
        }
    }
    /// A tile of the product with N rows and 64 columns. In b, four rows share each 32-bit word.
    unsafe fn tile<const N: usize>(p: u8, minus: u64, out: *mut u8, step: usize, a: *const u8, skip: usize, b: *const u8, quads: usize) {
        let zero = _mm512_setzero_si512();
        let mut s = [[zero; 4]; N];
        for k in 0..quads {
            let y = [0, 64, 128, 192].map(|v| load(b.add(256 * k + v)));
            for i in 0..N {
                let x = _mm512_set1_epi32(a.add(i * skip + 4 * k).cast::<i32>().read_unaligned());
                for v in 0..4 {
                    s[i][v] = _mm512_dpbusd_epi32(s[i][v], y[v], x);
                }
            }
        }
        let (pf, inverse, big, pb) =
            (_mm512_set1_ps(p as f32), _mm512_set1_ps(1. / p as f32), _mm512_set1_ps(12582912.), _mm512_set1_epi8(p as i8));
        for i in 0..N {
            let y = s[i].map(|x| _mm512_cvtepi32_ps(x));
            let y = y.map(|x| _mm512_cvtps_epi32(_mm512_fnmadd_ps(_mm512_sub_ps(_mm512_fmadd_ps(x, inverse, big), big), pf, x)));
            let r = _mm512_permutexvar_epi32(turn4(), pack16(pack32(y[0], y[1]), pack32(y[2], y[3])));
            let t = _mm512_add_epi8(_mm512_add_epi8(load(out.add(i * step)), pb), _mm512_mask_sub_epi8(r, minus, zero, r));
            let t = _mm512_min_epu8(t, _mm512_sub_epi8(t, pb));
            store(out.add(i * step), _mm512_min_epu8(t, _mm512_sub_epi8(t, pb)));
        }
    }
    /// Adds a * b to out, or subtracts it, for sizes m x k and k x n, where 64 divides n.
    pub fn product(p: u8, minus: bool, (out, step): (&mut [u8], usize), a: super::Rows, b: super::Rows, [m, k, n]: [usize; 3]) {
        const DEEP: usize = 512;
        let (wide, none) = ((393216 / k.clamp(1, DEEP) / 64 * 64).min(n), [0; 64]);
        assert!(n % 64 == 0 && m * step + n <= out.len() + step && m * a.1 + k + 3 <= a.0.len() + a.1 && k * b.1 + n <= b.0.len() + b.1);
        let mut packed = vec![0u8; (k.min(DEEP) + 3) * wide];
        for (q, j) in (0..k).step_by(DEEP).flat_map(|q| (0..n).step_by(wide.max(1)).map(move |j| (q, j))) {
            let (quads, tiles) = (DEEP.min(k - q).div_ceil(4), wide.min(n - j) / 64);
            // SAFETY: the sizes were checked above; at most 3 bytes past column k of a are read, and they are multiplied by 0.
            unsafe {
                for (h, t) in (0..quads).flat_map(|h| (0..tiles).map(move |t| (h, t))) {
                    let row = |i| if q + 4 * h + i < k { b.0.as_ptr().add((q + 4 * h + i) * b.1 + j + 64 * t) } else { none.as_ptr() };
                    let r = [0, 1, 2, 3].map(|i| _mm512_permutexvar_epi32(turn4(), load(row(i))));
                    let (e, f, g, i) = (mix_low(r[0], r[1]), mix_high(r[0], r[1]), mix_low(r[2], r[3]), mix_high(r[2], r[3]));
                    let o = [
                        _mm512_unpacklo_epi16(e, g),
                        _mm512_unpackhi_epi16(e, g),
                        _mm512_unpacklo_epi16(f, i),
                        _mm512_unpackhi_epi16(f, i),
                    ];
                    (0..4).for_each(|v| store(packed.as_mut_ptr().add((t * quads + h) * 256 + 64 * v), o[v]));
                }
                for (i, t) in (0..m).step_by(6).flat_map(|i| (0..tiles).map(move |t| (i, t))) {
                    let run = [tile::<1>, tile::<2>, tile::<3>, tile::<4>, tile::<5>, tile::<6>][5.min(m - i - 1)];
                    let (o, x) = (out.as_mut_ptr().add(i * step + j + 64 * t), a.0.as_ptr().add(i * a.1 + q));
                    run(p, (minus as u64).wrapping_neg(), o, step, x, a.1, packed.as_ptr().add(t * quads * 256), quads)
                }
            }
        }
    }
}
