//! The kernels of portable.rs with AVX-512 (BW, DQ, VNNI). The build selects this file only if the target has them.
#![allow(unsafe_op_in_unsafe_fn)]
use super::{Base, Mat, Packed, Rows, NONE};
use core::arch::x86_64::*;
pub(crate) const BACKEND: &str = "avx512";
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
unsafe fn fetch(p: *const u8) {
    _mm_prefetch(p.cast(), _MM_HINT_T0)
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
// Written out, because the compiler lowers these badly.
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
pub(crate) fn eliminate(p: u8, rows: &mut [[u16; 64]], j: usize, y: &[u16; 64]) {
    // SAFETY: every row has 128 bytes.
    unsafe {
        let (pv, inverse, y) =
            (_mm512_set1_epi16(p as i16), _mm512_set1_epi16((65536 / p as u32) as i16), [0, 32].map(|i| load(y[i..].as_ptr().cast())));
        for x in rows {
            let (c, x) = (_mm512_sub_epi16(pv, _mm512_set1_epi16(x[j] as i16)), x.as_mut_ptr().cast::<u8>());
            store(x, mul_add(pv, inverse, load(x), c, y[0]));
            store(x.add(64), mul_add(pv, inverse, load(x.add(64)), c, y[1]));
        }
    }
}
pub(crate) fn add_multiple(p: u8, x: &mut [u8], c: u8, y: &[u8]) {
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
#[inline(always)]
pub(crate) fn high_products(x: &mut [u16; 64], d: u16) {
    // SAFETY: x has 128 bytes.
    unsafe {
        [0, 32]
            .into_iter()
            .for_each(|i| store(x[i..].as_mut_ptr().cast(), mul_high(load(x[i..].as_ptr().cast()), _mm512_set1_epi16(d as i16))))
    }
}

/// Six rows times 16 NV columns. A sum under 2^31 is folded at bit 16 to a number under 2^24, which single precision reduces exactly.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn tile<const NV: usize>(
    p: u8,
    minus: u64,
    a: &[*const u8; 6],
    mut b: *const u8,
    quads: usize,
    c: &[*const u8; 6],
    o: &[*mut u8; 6],
    at: usize,
    m: u64,
) {
    let zero = _mm512_setzero_si512();
    let mut s = [[zero; NV]; 6];
    for k in 0..quads {
        let mut y = [zero; NV];
        for v in 0..NV {
            y[v] = _mm512_load_si512(b.add(v * 64).cast());
        }
        b = b.add(NV * 64);
        for i in 0..6 {
            let x = _mm512_set1_epi32(a[i].add(4 * k).cast::<i32>().read_unaligned());
            for v in 0..NV {
                s[i][v] = _mm512_dpbusd_epi32(s[i][v], y[v], x);
            }
        }
    }
    let (pf, inverse, big, pb) =
        (_mm512_set1_ps(p as f32), _mm512_set1_ps(1. / p as f32), _mm512_set1_ps(12582912.), _mm512_set1_epi8(p as i8));
    let (low, fold) = (_mm512_set1_epi32(65535), _mm512_set1_epi32(65536 % p as i32));
    macro_rules! finish { ($($i:literal)*) => {$({
        let mut y = [zero; 4];
        for v in 0..NV {
            let x = _mm512_add_epi32(_mm512_and_si512(s[$i][v], low), _mm512_madd_epi16(_mm512_srli_epi32(s[$i][v], 16), fold));
            let x = _mm512_cvtepi32_ps(x);
            y[v] = _mm512_cvtps_epi32(_mm512_fnmadd_ps(_mm512_sub_ps(_mm512_fmadd_ps(x, inverse, big), big), pf, x));
        }
        let r = _mm512_permutexvar_epi32(turn4(), pack16(pack32(y[0], y[1]), pack32(y[2], y[3])));
        let t = _mm512_add_epi8(_mm512_add_epi8(_mm512_maskz_loadu_epi8(m, c[$i].add(at).cast()), pb), _mm512_mask_sub_epi8(r, minus, zero, r));
        let t = _mm512_min_epu8(t, _mm512_sub_epi8(t, pb));
        _mm512_mask_storeu_epi8(o[$i].add(at).cast(), m, _mm512_min_epu8(t, _mm512_sub_epi8(t, pb)));
    })*}; }
    finish!(0 1 2 3 4 5);
}

impl Packed {
    /// Tiles of 64 columns; four rows share a 32-bit word.
    pub(crate) fn set(&mut self, Rows(b, rows, from): Rows, columns: usize) {
        assert!(from + columns <= b.stride);
        (self.inner, self.columns) = (rows.len(), columns);
        let quads = rows.len().div_ceil(4);
        self.m.shape(4 * quads * columns.div_ceil(64), 64);
        let (src, out) = (b.bytes().as_ptr(), self.m.bytes_mut().as_mut_ptr());
        for (h, four) in rows.chunks(4).enumerate() {
            let at: [usize; 4] = core::array::from_fn(|i| b.read_at(*four.get(i).unwrap_or(&NONE)) + from);
            for t in 0..columns.div_ceil(64) {
                let w = (columns - t * 64).min(64);
                let nv = w.div_ceil(16);
                // SAFETY: the masked loads stay inside a row; the tile t has 256 bytes for each quad.
                unsafe {
                    let r = at.map(|x| _mm512_permutexvar_epi32(turn4(), _mm512_maskz_loadu_epi8(mask(w), src.add(x + t * 64).cast())));
                    let (e, f, g, i) = (mix_low(r[0], r[1]), mix_high(r[0], r[1]), mix_low(r[2], r[3]), mix_high(r[2], r[3]));
                    let o = [
                        _mm512_unpacklo_epi16(e, g),
                        _mm512_unpackhi_epi16(e, g),
                        _mm512_unpacklo_epi16(f, i),
                        _mm512_unpackhi_epi16(f, i),
                    ];
                    for v in 0..nv {
                        store(out.add(t * quads * 256 + (h * nv + v) * 64), o[v]);
                    }
                }
            }
        }
    }
    pub(crate) fn product(&mut self, p: u8, minus: bool, Rows(a, arows, from): Rows, base: Base, out: &mut Mat, rows: &[u32]) {
        let (m, n, quads) = (rows.len(), self.columns, self.inner.div_ceil(4));
        assert!(from + self.inner <= a.stride && n <= out.stride && arows.len() == m);
        self.work += (m * self.inner * n) as u64;
        let (pa, po, pb) = (a.bytes().as_ptr(), out.bytes_mut().as_mut_ptr(), self.m.bytes().as_ptr());
        let get = |x: &[u32], i: usize| *x.get(i).unwrap_or(&NONE);
        let groups: Vec<([*const u8; 6], [*const u8; 6], [*mut u8; 6])> = (0..m + 6)
            .step_by(6)
            .map(|i| {
                let c = |j| match base {
                    Base::Zero => po.wrapping_add(out.read_at(NONE)).cast_const(),
                    Base::Same => po.wrapping_add(out.read_at(get(rows, j))).cast_const(),
                    Base::Other(c, at) => {
                        assert!(n <= c.stride && at.len() == m);
                        c.bytes().as_ptr().wrapping_add(c.read_at(get(at, j)))
                    }
                };
                use core::array::from_fn as six;
                (
                    six(|j| pa.wrapping_add(a.read_at(get(arows, i + j)) + from)),
                    six(|j| c(i + j)),
                    six(|j| po.wrapping_add(out.write_at(get(rows, i + j)))),
                )
            })
            .collect();
        let tiles = n.div_ceil(64);
        let chunk = tiles.div_ceil((tiles * quads * 256).div_ceil(400_000).max(1)).max(1);
        let ahead = self.inner.div_ceil(64).div_ceil(chunk);
        let minus = (minus as u64).wrapping_neg();
        for t0 in (0..tiles).step_by(chunk) {
            for pair in groups.windows(2) {
                let ((x, c, o), next) = (&pair[0], &pair[1]);
                for t in t0..tiles.min(t0 + chunk) {
                    let w = (n - t * 64).min(64);
                    // SAFETY: rows were checked above; a row of a is read at most 3 bytes past its end, inside the buffer, against zeros.
                    unsafe {
                        if quads > 16 && tiles > 1 {
                            for i in 0..6 {
                                fetch(next.1[i].wrapping_add(t * 64));
                                (ahead * (t - t0)..ahead * (t + 1 - t0)).for_each(|u| fetch(next.0[i].wrapping_add(64 * u)));
                            }
                        }
                        let b = pb.add(t * quads * 256);
                        [tile::<1>, tile::<2>, tile::<3>, tile::<4>][(w - 1) / 16](p, minus, x, b, quads, c, o, t * 64, mask(w));
                    }
                }
            }
        }
    }
}

#[inline(always)]
unsafe fn four_lanes(a: *const u8, b: *const u8, c: *const u8, d: *const u8, j: usize) -> V {
    let o;
    core::arch::asm!("vbroadcasti32x4 {0},[{1}+{5}]", "vinserti32x4 {0},{0},[{2}+{5}],1", "vinserti32x4 {0},{0},[{3}+{5}],2", "vinserti32x4 {0},{0},[{4}+{5}],3",
        out(zmm_reg) o, in(reg) a, in(reg) b, in(reg) c, in(reg) d, in(reg) j, options(pure, readonly, nostack));
    o
}
pub(crate) fn transpose(a: &Mat, arows: &[u32], out: &mut Mat, rows: &[u32]) {
    let (m, n) = (arows.len(), rows.len());
    assert!(n <= a.stride && m <= out.stride);
    let (pa, po) = (a.bytes().as_ptr(), out.bytes_mut().as_mut_ptr());
    let src: Vec<*const u8> =
        (0..m.next_multiple_of(64) + 64).map(|i| pa.wrapping_add(a.read_at(*arows.get(i).unwrap_or(&NONE)))).collect();
    let dst: Vec<*mut u8> = (0..n.next_multiple_of(16)).map(|i| po.wrapping_add(out.write_at(*rows.get(i).unwrap_or(&NONE)))).collect();
    for j1 in (0..n).step_by(64) {
        for i0 in (0..m).step_by(64) {
            let s: &[*const u8; 128] = src[i0..i0 + 128].try_into().unwrap();
            for j0 in (j1..n.min(j1 + 64)).step_by(16) {
                let d: &[*mut u8; 16] = dst[j0..j0 + 16].try_into().unwrap();
                // SAFETY: strides are multiples of 64 and at least n and m, so 16 bytes at j0 and 64 at i0 lie inside the rows.
                unsafe {
                    let mut v = [_mm512_setzero_si512(); 16];
                    for i in 0..16 {
                        fetch(d[i].wrapping_add(i0 + 64));
                        fetch(s[64 + i + j0 % 64].wrapping_add(j1));
                        v[i] = four_lanes(s[i], s[i + 16], s[i + 32], s[i + 48], j0);
                    }
                    macro_rules! step {
                        () => {
                            let o = v;
                            for i in 0..8 {
                                v[2 * i] = mix_low(o[i], o[i + 8]);
                                v[2 * i + 1] = mix_high(o[i], o[i + 8]);
                            }
                        };
                    }
                    step!();
                    step!();
                    step!();
                    step!();
                    for j in 0..16 {
                        store(d[j].add(i0), v[j]);
                    }
                }
            }
        }
    }
}
pub(crate) fn dot(x: &[u8], y: &[u8]) -> u32 {
    assert!(x.len() == y.len());
    // SAFETY: the loads are masked to the slices.
    unsafe {
        let mut s = _mm512_setzero_si512();
        for t in (0..x.len()).step_by(64) {
            let m = mask(x.len() - t);
            s = _mm512_dpbusd_epi32(
                s,
                _mm512_maskz_loadu_epi8(m, x.as_ptr().add(t).cast()),
                _mm512_maskz_loadu_epi8(m, y.as_ptr().add(t).cast()),
            );
        }
        _mm512_reduce_add_epi32(s) as u32
    }
}
pub(crate) struct Codec {
    p: u64,
    bits: usize,
    /// Group i starts at bit shift[i] of the 16-bit word gather[4i]; an output word comes from two groups.
    shift: [u64; 8],
    gather: [u16; 32],
    scatter: [[u16; 32]; 2],
}
impl Codec {
    pub(crate) fn new(p: u8, bits: usize) -> Codec {
        use core::array::from_fn as table;
        let part = |w: usize, g: usize| (4 * g + w - bits * g / 16) as u16;
        let scatter = [table(|w| part(w, 16 * w / bits)), table(|w| part(w, ((16 * w + 15) / bits).min(7)))];
        Codec {
            p: p as u64,
            bits,
            shift: table(|i| (bits * i % 16) as u64),
            gather: table(|i| (bits * (i / 4) / 16 + i % 4) as u16),
            scatter,
        }
    }
    pub(crate) fn encode(&self, x: &[u8], out: &mut [u8]) {
        assert!(out.len() == (x.len().div_ceil(8) * self.bits).div_ceil(8));
        // SAFETY: loads and stores are masked to the slices.
        unsafe {
            let (p1, p2, p4) = (
                _mm512_set1_epi16((self.p << 8 | 1) as i16),
                _mm512_set1_epi32((self.p.pow(2) << 16 | 1) as i32),
                _mm512_set1_epi64(self.p.pow(4) as i64),
            );
            let (shift, a, b) =
                (load(self.shift.as_ptr().cast()), load(self.scatter[0].as_ptr().cast()), load(self.scatter[1].as_ptr().cast()));
            for t in 0..x.len().div_ceil(64) {
                let y = _mm512_madd_epi16(
                    _mm512_maddubs_epi16(_mm512_maskz_loadu_epi8(mask(x.len() - 64 * t), x.as_ptr().add(64 * t).cast()), p1),
                    p2,
                );
                let y = _mm512_sllv_epi64(
                    _mm512_add_epi64(_mm512_maskz_mov_epi32(0x5555, y), _mm512_mul_epu32(_mm512_srli_epi64(y, 32), p4)),
                    shift,
                );
                let y = _mm512_or_si512(_mm512_permutexvar_epi16(a, y), _mm512_permutexvar_epi16(b, y));
                _mm512_mask_storeu_epi8(out.as_mut_ptr().add(self.bits * t).cast(), mask(self.bits.min(out.len() - self.bits * t)), y);
            }
        }
    }
    pub(crate) fn decode(&self, bytes: &[u8], x: &mut [u8]) -> bool {
        assert!(x.len() == bytes.len().div_ceil(self.bits) * 64);
        // SAFETY: loads are masked to the slice, and x has 64 bytes for each.
        unsafe {
            let (p1, p2, p4) =
                (_mm512_set1_epi16(self.p as i16), _mm512_set1_epi32(self.p.pow(2) as i32), _mm512_set1_epi64(self.p.pow(4) as i64));
            let (i1, i2) = (_mm512_set1_epi16((65536 / self.p) as i16), _mm512_set1_ps(0.999999 / self.p.pow(2) as f32));
            let (i4, half) = (_mm512_set1_pd(1. / self.p.pow(4) as f64), _mm512_set1_pd(0.5 / self.p.pow(4) as f64));
            let (shift, gather, all) =
                (load(self.shift.as_ptr().cast()), load(self.gather.as_ptr().cast()), _mm512_set1_epi64((1 << self.bits) - 1));
            let mut over = 0;
            for t in 0..x.len() / 64 {
                let y = _mm512_maskz_loadu_epi8(mask(self.bits.min(bytes.len() - self.bits * t)), bytes.as_ptr().add(self.bits * t).cast());
                let y = _mm512_and_si512(_mm512_srlv_epi64(_mm512_permutexvar_epi16(gather, y), shift), all);
                let q = _mm512_cvttpd_epu64(_mm512_fmadd_pd(_mm512_cvtepu64_pd(y), i4, half));
                over |= _mm512_cmpge_epu64_mask(q, p4);
                let y = _mm512_or_si512(_mm512_sub_epi64(y, _mm512_mul_epu32(q, p4)), _mm512_slli_epi64(q, 32));
                // The next two quotients may be one too small; quotient and remainder are corrected together.
                let q = _mm512_cvttps_epi32(_mm512_mul_ps(_mm512_cvtepi32_ps(y), i2));
                let r = _mm512_sub_epi32(y, _mm512_madd_epi16(q, p2));
                let y = _mm512_add_epi32(r, _mm512_slli_epi32(q, 16));
                let y = _mm512_mask_add_epi32(y, _mm512_cmpge_epu32_mask(r, p2), y, _mm512_sub_epi32(_mm512_set1_epi32(1 << 16), p2));
                let q = mul_high(y, i1);
                let r = _mm512_sub_epi16(y, _mm512_mullo_epi16(q, p1));
                let y = _mm512_add_epi16(r, _mm512_slli_epi16(q, 8));
                store(
                    x.as_mut_ptr().add(64 * t),
                    _mm512_mask_add_epi16(y, _mm512_cmpge_epu16_mask(r, p1), y, _mm512_sub_epi16(_mm512_set1_epi16(1 << 8), p1)),
                );
            }
            over == 0
        }
    }
}
#[inline(always)]
pub(crate) fn low_products(x: &[u16; 64], d: u16, limit: u16) -> u64 {
    // SAFETY: x has 128 bytes.
    unsafe {
        let half = |i: usize| {
            _mm512_cmplt_epu16_mask(
                _mm512_mullo_epi16(load(x.as_ptr().add(i).cast()), _mm512_set1_epi16(d as i16)),
                _mm512_set1_epi16(limit as i16),
            )
        };
        half(0) as u64 | (half(32) as u64) << 32
    }
}
pub(crate) fn route(m: &mut Mat, rows: &[u32], columns: usize, swaps: &[[u32; 3]], strip: &mut Mat) {
    #[inline(always)]
    unsafe fn pass<const N: usize>(rows: &[*mut u8], at: usize, swaps: &[[u32; 3]], s: *mut V) {
        (0..rows.len() * N).for_each(|i| *s.add(i) = load(rows[i / N].add(at + i % N * 64)));
        for [i, j, mask] in swaps {
            let (a, b, mask) = (s.add(N * *i as usize), s.add(N * *j as usize), _mm512_set1_epi32(*mask as i32));
            for v in 0..N {
                let (x, y) = (*a.add(v), *b.add(v));
                (*a.add(v), *b.add(v)) = (_mm512_ternarylogic_epi32(mask, y, x, 0xCA), _mm512_ternarylogic_epi32(mask, x, y, 0xCA));
            }
        }
        (0..rows.len() * N).for_each(|i| store(rows[i / N].add(at + i % N * 64), *s.add(i)));
    }
    assert!(columns <= m.stride && swaps.iter().fold(0, |top, s| top.max(s[0] + 1).max(s[1] + 1)) as usize <= rows.len());
    strip.shape(2 * rows.len(), 64);
    let (p, s) = (m.bytes_mut().as_mut_ptr(), strip.bytes_mut().as_mut_ptr().cast());
    let rows: Vec<*mut u8> = rows.iter().map(|i| p.wrapping_add(m.write_at(*i))).collect();
    for at in (0..columns).step_by(128) {
        // SAFETY: the strip is aligned and has two lines for each row; indices and columns were checked above.
        unsafe { (if at + 64 < columns { pass::<2> } else { pass::<1> })(&rows, at, swaps, s) }
    }
}
pub(crate) fn keccak8(state: &mut [[u64; 8]; 25]) {
    // SAFETY: 25 vectors of 64 bytes are read and written.
    unsafe {
        let mut a: [V; 25] = core::array::from_fn(|j| load(state[j].as_ptr().cast()));
        for rc in crate::scheme::keccak::RC {
            let mut c = [a[0]; 5];
            for x in 0..5 {
                c[x] = _mm512_ternarylogic_epi64(_mm512_ternarylogic_epi64(a[x], a[x + 5], a[x + 10], 0x96), a[x + 15], a[x + 20], 0x96);
            }
            let e = c.map(|x| _mm512_rol_epi64(x, 1));
            let mut b = a;
            macro_rules! turn { ($($i:literal $n:literal),*) => {$(
                b[$i / 5 + 5 * ((2 * ($i % 5) + 3 * ($i / 5)) % 5)] = _mm512_rol_epi64(_mm512_ternarylogic_epi64(a[$i], c[($i + 4) % 5], e[($i + 1) % 5], 0x96), $n);
            )*}; }
            turn!(0 0, 1 1, 2 62, 3 28, 4 27, 5 36, 6 44, 7 6, 8 55, 9 20, 10 3, 11 10, 12 43, 13 25, 14 39, 15 41, 16 45, 17 15, 18 21, 19 8, 20 18, 21 2, 22 61, 23 56, 24 14);
            for y in 0..5 {
                for x in 0..5 {
                    a[x + 5 * y] = _mm512_ternarylogic_epi64(b[x + 5 * y], b[(x + 1) % 5 + 5 * y], b[(x + 2) % 5 + 5 * y], 0xD2);
                }
            }
            a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(rc as i64));
        }
        (0..25).for_each(|j| store(state[j].as_mut_ptr().cast(), a[j]));
    }
}
pub(crate) fn absorb8(a: &mut [[u64; 8]; 25], first: usize, count: usize, data: &[u8], at: usize, step: usize) {
    assert!(at + 8 * count + 7 * step <= data.len() && step < 1 << 24);
    // SAFETY: the last byte gathered is inside data, by the assertion.
    unsafe {
        let lanes = _mm256_mullo_epi32(_mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7), _mm256_set1_epi32(step as i32));
        for (j, x) in a[first..first + count].iter_mut().enumerate() {
            let y = _mm512_i32gather_epi64::<1>(lanes, data.as_ptr().add(at + 8 * j).cast());
            store(x.as_mut_ptr().cast(), _mm512_xor_si512(load(x.as_ptr().cast()), y));
        }
    }
}
