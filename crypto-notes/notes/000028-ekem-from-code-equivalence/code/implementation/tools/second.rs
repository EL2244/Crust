//! A second implementation of eKEM, which generates the test vectors. It does not run in constant time and needs AVX-512 VNNI.
//!
//!     rustc -O --edition 2021 -C target-cpu=native second.rs
//!     ./second p n w kappa seed set-byte [number of modified ciphertexts]
//!
//! The environment variable SLACK replaces the number 4096 in Expand. vectors.sh describes the output.
use std::arch::x86_64::*;
static mut P: u32 = 37;
static mut BYTE: u8 = 252;
fn p() -> u32 {
    unsafe { P }
}
fn neg(a: u8) -> u8 {
    if a == 0 {
        0
    } else {
        p() as u8 - a
    }
}
fn negs(a: &[u8]) -> Vec<u8> {
    a.iter().map(|&x| neg(x)).collect()
}
// Keccak-f[1600] (FIPS 202, sections 3.2 to 3.4); lane (x, y) is a[x + 5 * y], bit z of a lane has weight 2^z.
const RHO: [u32; 25] = {
    let (mut offsets, mut x, mut y, mut t) = ([0; 25], 1, 0, 0); // Algorithm 2: the offset of each lane
    while t < 24 {
        offsets[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64;
        (x, y, t) = (y, (2 * x + 3 * y) % 5, t + 1);
    }
    offsets
};
const fn rc(t: usize) -> u64 {
    let (mut r, mut i) = (1u16, 0); // Algorithm 5: bit k of r is R[k]
    while i < t % 255 {
        r <<= 1; // R = 0 || R
        (r, i) = ((r ^ (0x71 * (r >> 8))) & 0xff, i + 1); // add R[8] to R[0], R[4], R[5], R[6]; keep 8 bits
    }
    (r & 1) as u64
}
const RC: [u64; 24] = {
    let (mut constants, mut t) = ([0; 24], 0); // Algorithm 6: bit 2^j - 1 of round i's constant is rc(t), t = j + 7i
    while t < 7 * 24 {
        constants[t / 7] |= rc(t) << ((1 << (t % 7)) - 1);
        t += 1;
    }
    constants
};
fn lanes(f: impl Fn(usize, usize) -> u64) -> [u64; 25] {
    let mut state = [0; 25]; // the state whose lane (x, y) is f(x, y)
    (0..5).for_each(|y| (0..5).for_each(|x| state[x + 5 * y] = f(x, y)));
    state
}
fn keccak(a: &mut [u64; 25]) {
    for constant in RC {
        let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]); // theta: column parities
        *a = lanes(|x, y| a[x + 5 * y] ^ c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1)); // theta: add the neighbouring parities
        *a = lanes(|x, y| a[x + 5 * y].rotate_left(RHO[x + 5 * y])); // rho
        let b = lanes(|x, y| a[(x + 3 * y) % 5 + 5 * x]); // pi: A'[x, y] = A[(x + 3y) mod 5, x]
        *a = lanes(|x, y| b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y])); // chi
        a[0] ^= constant; // iota
    }
}
fn shake(mut m: Vec<u8>, len: usize) -> Vec<u8> {
    let (mut a, mut o) = ([0u64; 25], Vec::with_capacity(len + 136));
    m.push(0x1f);
    m.resize(m.len().next_multiple_of(136), 0);
    *m.last_mut().unwrap() |= 0x80;
    for b in m.chunks(136) {
        for (x, y) in a.iter_mut().zip(b.chunks(8)) {
            *x ^= u64::from_le_bytes(y.try_into().unwrap())
        }
        keccak(&mut a)
    }
    loop {
        for x in &a[..17] {
            o.extend_from_slice(&x.to_le_bytes())
        }
        if o.len() >= len {
            o.truncate(len);
            return o;
        }
        keccak(&mut a)
    }
}
/// The first len bytes of SHAKE256([k, x] || y).
fn h(k: u8, x: &[&[u8]], y: &[u8], len: usize) -> Vec<u8> {
    let mut m = [b"eKEM-code-equiv", &[k, unsafe { BYTE }][..], &x.concat()].concat();
    m.resize(128, 0);
    m.extend_from_slice(y);
    shake(m, len)
}
/// Tree_k(x, y).
fn pieces(k: u8, x: &[u8], y: &[u8]) -> Vec<u8> {
    let l = y.len().div_ceil(64);
    (0..64)
        .flat_map(|i| {
            let mut z = y[y.len().min(i * l)..y.len().min(i * l + l)].to_vec();
            z.resize(l, 0);
            h(k, &[x, &[i as u8]], &z, 272)
        })
        .collect()
}
/// The first len bytes of Stream_k(x || y).
fn stream(k: u8, x: &[u8], y: &[u8], len: usize) -> Vec<u8> {
    (0u64..).flat_map(|i| h(k, &[x, y, &i.to_le_bytes()], &[], 136)).take(len).collect()
}
/// A matrix with r rows and c columns, whose rows are s bytes apart.
#[derive(Clone)]
struct M {
    r: usize,
    c: usize,
    s: usize,
    d: Vec<u8>,
}
impl std::ops::Index<usize> for M {
    type Output = [u8];
    fn index(&self, i: usize) -> &[u8] {
        &self.d[i * self.s..][..self.c]
    }
}
impl std::ops::IndexMut<usize> for M {
    fn index_mut(&mut self, i: usize) -> &mut [u8] {
        &mut self.d[i * self.s..][..self.c]
    }
}
/// Adds a product to a tile of N rows and 64 columns.
unsafe fn tile<const N: usize>(c: *mut u8, cs: usize, a: *const u8, s: usize, b: *const u8, k: usize) {
    let mut t = [[_mm512_setzero_si512(); 4]; N];
    for q in 0..k {
        let y = [0, 1, 2, 3].map(|j| _mm512_loadu_si512(b.add(256 * q + 64 * j).cast()));
        for i in 0..N {
            let x = _mm512_set1_epi32(a.add(i * s + 4 * q).cast::<i32>().read_unaligned());
            for j in 0..4 {
                t[i][j] = _mm512_dpbusd_epi32(t[i][j], x, y[j])
            }
        }
    }
    let (u, m) = (_mm512_set1_ps(1. / P as f32), _mm512_set1_epi32(P as i32));
    for i in 0..N {
        for j in 0..4 {
            let o = c.add(i * cs + 16 * j);
            let v = _mm512_add_epi32(t[i][j], _mm512_cvtepu8_epi32(_mm_loadu_si128(o.cast())));
            let q = _mm512_cvttps_epi32(_mm512_mul_ps(_mm512_add_ps(_mm512_cvtepi32_ps(v), _mm512_set1_ps(0.5)), u));
            _mm_storeu_si128(o.cast(), _mm512_cvtepi32_epi8(_mm512_sub_epi32(v, _mm512_mullo_epi32(q, m))))
        }
    }
}
impl M {
    fn new(r: usize, c: usize) -> M {
        let s = c / 64 * 64 + 64;
        M { r, c, s, d: vec![0; r * s] }
    }
    fn of(r: usize, c: usize, mut f: impl FnMut(usize) -> Vec<u8>) -> M {
        let mut m = M::new(r, c);
        for i in 0..r {
            m[i].copy_from_slice(&f(i))
        }
        m
    }
    fn t(&self) -> M {
        let mut m = M::new(self.c, self.r);
        for a in (0..self.r).step_by(64) {
            for j in 0..self.c {
                for i in a..self.r.min(a + 64) {
                    m.d[j * m.s + i] = self.d[i * self.s + j]
                }
            }
        }
        m
    }
    /// self += a * b on the columns from j0 on.
    fn add(&mut self, a: &M, b: &M, j0: usize) {
        let mut k = vec![0u8; 1 << 19];
        for q in (0..b.r).step_by(256) {
            let n = (b.r - q).min(256);
            let (l, on): (_, Vec<usize>) = (
                n.div_ceil(4),
                (0..a.r).step_by(6).filter(|&i| (i..a.r.min(i + 6)).any(|i| a[i][q..q + n].iter().any(|&x| x > 0))).collect(),
            );
            for j in (j0 / 64 * 64..b.s).step_by(2048) {
                let e = b.s.min(j + 2048);
                for r in 0..4 * l {
                    for c in j..e {
                        k[((c - j) / 64 * l + r / 4) * 256 + c % 64 * 4 + r % 4] = if r < n { b.d[(q + r) * b.s + c] } else { 0 }
                    }
                }
                for &i in &on {
                    for c in (j..e).step_by(64) {
                        unsafe {
                            let (x, y, z) =
                                (self.d.as_mut_ptr().add(i * self.s + c), a.d.as_ptr().add(i * a.s + q), k.as_ptr().add((c - j) * 4 * l));
                            if i + 6 <= a.r {
                                tile::<6>(x, self.s, y, a.s, z, l)
                            } else {
                                for t in 0..a.r - i {
                                    tile::<1>(x.add(t * self.s), 0, y.add(t * a.s), 0, z, l)
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    fn mul(&self, b: &M) -> M {
        let mut m = M::new(self.r, b.c);
        m.add(self, b, 0);
        m
    }
    fn swap(&mut self, i: usize, j: usize) {
        if i < j {
            let (a, b) = self.d.split_at_mut(j * self.s);
            a[i * self.s..][..self.s].swap_with_slice(&mut b[..self.s])
        }
    }
    /// Echelon form on the first c columns, reduced if `up`. Returns the pivots.
    fn clear(&mut self, c: usize, up: bool) -> Vec<usize> {
        let (mut piv, mut j0, q) = (vec![], 0, p() as u16);
        let m = 65536 / p() + 1;
        while j0 < c && piv.len() < self.r {
            let r = piv.len();
            let Some(i) = (r..self.r).find(|&i| self[i][j0] > 0) else {
                j0 += 1;
                continue;
            };
            self.swap(r, i);
            let (b, t) = ((c - j0).min(256), (self.r - r).min(280));
            let (mut w, mut j) = (M::of(t, b + 256, |i| [&self[r + i][j0..j0 + b], &[0; 256]].concat()), 0);
            while j < b {
                let k = piv.len() - r;
                if let Some(i) = (k..t).find(|&i| w[i][j] > 0) {
                    w.swap(k, i);
                    self.swap(r + k, r + i);
                    w[k][b + k] = 1;
                    let u = (1..q).find(|x| x * w[k][j] as u16 % q == 1).unwrap();
                    let y: Vec<u8> = w[k][j..=b + k].iter().map(|&x| (x as u16 * u % q) as u8).collect();
                    for i in 0..t {
                        let f = neg(w[i][j]) as u32;
                        if f > 0 {
                            for (x, y) in w[i][j..].iter_mut().zip(&y) {
                                let v = *x as u32 + f * *y as u32;
                                *x = (v - (v * m >> 16) * q as u32) as u8
                            }
                        }
                    }
                    w[k][j..=b + k].copy_from_slice(&y);
                    piv.push(j0 + j)
                } else if r + t < self.r {
                    break;
                }
                j += 1
            }
            let (k, mut top) = (piv.len() - r, M::new(piv.len() - r, self.c));
            top.add(&M::of(k, k, |i| w[i][b..b + k].to_vec()), &M { r: k, d: self.d[r * self.s..(r + k) * self.s].to_vec(), ..*self }, j0);
            let f = M::of(self.r, k, |i| {
                if i < r + k && (i >= r || !up) {
                    vec![0; k]
                } else {
                    piv[r..].iter().map(|&j| neg(self[i][j])).collect()
                }
            });
            self.add(&f, &top, j0);
            self.d[r * self.s..(r + k) * self.s].copy_from_slice(&top.d);
            j0 += j
        }
        piv
    }
    /// A basis of the x with self * x = 0, one row for each free column.
    fn kernel(mut self) -> M {
        let q = self.clear(self.c, true);
        let (f, t) = (rest(&q, self.c), self.t());
        M::of(f.len(), self.c, |i| {
            let mut y = vec![0; self.c];
            y[f[i]] = 1;
            for (j, a) in q.iter().zip(&t[f[i]]) {
                y[*j] = neg(*a)
            }
            y
        })
    }
    /// The upper triangle of the n columns from `at` on, with the diagonal if `off` is 0.
    fn tri(&self, n: usize, at: usize, off: usize) -> Vec<u8> {
        (0..n).flat_map(|i| &self[i][at + i + off..at + n]).copied().collect()
    }
}
/// The indices below n that are not in the sorted list q.
fn rest(q: &[usize], n: usize) -> Vec<usize> {
    (0..n).filter(|j| q.binary_search(j).is_err()).collect()
}
fn pick(y: &[u8], c: &[usize]) -> Vec<u8> {
    c.iter().map(|&j| y[j]).collect()
}
fn unit(n: usize, i: usize) -> Vec<u8> {
    (0..n).map(|j| (i == j) as u8).collect()
}
/// Encodes n bits, of which those in `on` are set, and the symbols x.
fn write(n: usize, on: &[usize], x: &[u8]) -> Vec<u8> {
    let mut o = vec![0; n.div_ceil(8)];
    for k in on {
        o[k / 8] |= 1 << k % 8
    }
    o.extend(x.chunks(3).flat_map(|c| (c.iter().rev().fold(0, |s, &a| s * p() + a as u32) as u16).to_le_bytes()));
    o
}
/// The number of bytes for n bits and l symbols.
fn size(n: usize, l: usize) -> usize {
    n.div_ceil(8) + 2 * l.div_ceil(3)
}
/// The triples of symbols of those two-byte integers that are below `top`.
fn threes(x: &[u8], top: u32) -> Vec<u8> {
    let t: Vec<[u8; 3]> = (0..top).map(|v| [v % p(), v / p() % p(), v / p() / p() % p()].map(|a| a as u8)).collect();
    x.chunks(2).filter_map(|b| t.get(b[0] as usize + 256 * b[1] as usize)).flatten().copied().collect()
}
/// Decodes n bits and l symbols, or returns None if the encoding is not valid.
fn read(x: &[u8], n: usize, l: usize) -> Option<(Vec<usize>, Vec<u8>)> {
    let (on, y): (Vec<usize>, _) =
        ((0..n.next_multiple_of(8)).filter(|k| x[k / 8] >> k % 8 & 1 == 1).collect(), threes(&x[n.div_ceil(8)..size(n, l)], p().pow(3)));
    (on.iter().all(|&k| k < n) && y.len() == l.next_multiple_of(3) && y[l..].iter().all(|&a| a == 0)).then_some((on, y))
}
/// Completes u to u - u^T on the first n rows and columns, and symmetrically elsewhere.
fn skew(mut u: M, n: usize) -> M {
    let t = u.t();
    for i in 0..u.r {
        for j in 0..u.c {
            u[i][j] += if i < n && j < n {
                neg(t[i][j])
            } else if i == j {
                0
            } else {
                t[i][j]
            }
        }
    }
    u
}
/// The length of the tag.
const TAU: usize = 272;
/// The sizes n, h, w, G, R and h + w, the square root of -1, kappa, and the number of extra integers that Expand reads.
struct S {
    n: usize,
    h: usize,
    w: usize,
    g: usize,
    r: usize,
    k: usize,
    al: u32,
    ka: usize,
    slack: usize,
}
impl S {
    /// A code with its functional is held as (T t; t 0). It maps (x, 0) to (xT, x.t); (x, 1) gives the coset of theta = (0, t).
    fn expand(&self, sd0: &[u8], key: &[u8]) -> Option<M> {
        let (r, l0, c) = (self.r, self.r * (self.r + 1) / 2 - self.w * (self.w - 1) / 2, p().pow(3));
        let (x, mut at, mut u) =
            (threes(&h(9, &[sd0], &[], 2 * ((13 * l0.div_ceil(3)).div_ceil(10) + self.slack)), 65536 / c * c), 0, M::new(r + 1, r + 1));
        if x.len() < l0 {
            return None;
        }
        for i in 0..r {
            if i < self.k {
                u[i][i + 1..r].copy_from_slice(&x[at..at + r - i - 1]);
                at += r - i - 1
            }
            u[i][r] = x[l0 - r + i]
        }
        for (j, d) in threes(key, p().pow(3)).iter().enumerate() {
            u[self.k + j][r] = (u[self.k + j][r] + neg(*d)) % p() as u8
        }
        drop(x);
        Some(skew(u, r))
    }
    /// Decodes (C_1, t_1) from a public key.
    fn s1(&self, pk: &[u8]) -> Option<M> {
        let (h, w, g, r, l) = (self.h, self.w, self.g, self.r, self.h * (self.h - 1) / 2);
        let (q, x) = read(&pk[66..], self.k, l + h * g + r)?;
        let (o, mut u, mut at) = ([&q[..], &rest(&q, r)].concat(), M::new(r + 1, r + 1), 0);
        if q.len() != h || (0..h).any(|i| (0..w).any(|j| o[h + j] < q[i] && x[l + g * i + w + j] > 0)) {
            return None;
        }
        for i in 0..r {
            let y = &mut u[o[i]];
            if i < h {
                for (j, a) in o[i + 1..].iter().zip(x[at..at + h - i - 1].iter().chain(&x[l + g * i..])) {
                    y[*j] = *a
                }
                at += h - i - 1
            } else if i < self.k {
                y[i + w] = neg(1)
            }
            y[r] = x[l + g * h + i]
        }
        drop(x);
        Some(skew(u, r))
    }
    /// The positions by decreasing integer, and in a tie by decreasing index.
    fn order(&self, x: &[u8]) -> Vec<usize> {
        let mut o: Vec<usize> = (0..self.n).collect();
        o.sort_by(|&a, &b| (&x[46 * b..][..46], b).cmp(&(&x[46 * a..][..46], a)));
        o
    }
    /// The entries at the positions, from the coordinates (x, z).
    fn places(&self, x: &[u8], z: &[u8]) -> Vec<u8> {
        (0..self.n)
            .map(|s| ((x[s / 2] as u32 + (p() / 2 + 1 - s as u32 % 2) * z[s / 2] as u32) * [1, self.al][s % 2] % p()) as u8)
            .collect()
    }
    /// The inverse of `places`.
    fn xz(&self, a: &[u8]) -> (Vec<u8>, Vec<u8>) {
        a.chunks(2)
            .map(|a| {
                (
                    ((a[0] as u32 + self.al * neg(a[1]) as u32) * (p() / 2 + 1) % p()) as u8,
                    ((a[0] as u32 + self.al * a[1] as u32) % p()) as u8,
                )
            })
            .unzip()
    }
    /// Exchanges X_i and Z_i for each i in `marks`. Then negates X_i if `minus` is 0, or Z_i if it is 1.
    fn turn(&self, a: &mut M, marks: &[usize], minus: usize) {
        for i in 0..a.r {
            for &j in marks {
                a[i].swap(j, self.g + j);
                if minus < 2 {
                    a[i][minus * self.g + j] = neg(a[i][minus * self.g + j])
                }
            }
        }
    }
    /// Brings a basis of Delta or Gamma to the form (1 Sigma), and returns the i at which it had to exchange X_i and Z_i.
    fn mark(&self, a: &mut M, minus: usize) -> Option<Vec<usize>> {
        let q = a.clear(2 * self.g, true);
        if (a.r, q.len()) != (self.g, self.g) {
            return None;
        }
        let m = rest(&q, self.g);
        self.turn(a, &m, minus);
        a.clear(self.g, true);
        Some(m)
    }
    /// Decodes Delta (gram = 0) or Gamma (gram = 1).
    fn unmark(&self, x: &[u8], gram: usize) -> Option<M> {
        let g = self.g;
        let ((m, x), mut at, mut u) = (read(x, g, g * (g + 4 * gram - 1) / 2)?, 0, M::new(g, g));
        for i in 0..g {
            let l = g - i - 1 + gram;
            u[i][g - l..].copy_from_slice(&x[at..at + l]);
            at += l
        }
        if m.iter().any(|&i| u[i].iter().any(|&a| a > 0)) {
            return None;
        }
        let (u, t) = (skew(u, g - g * gram), if gram == 1 { x[at..at + g].to_vec() } else { vec![0; g] });
        let mut a =
            M::of(
                g + 1,
                2 * g + 1,
                |i| if i < g { [&unit(g, i), &u[i], &t[i..=i]].concat() } else { [&unit(g, i), &t[..], &[0]].concat() },
            );
        self.turn(&mut a, &m, 2 - 2 * gram);
        Some(a)
    }
    /// The public key and the secret key for the seed r0.
    fn keygen(&self, r0: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
        let (n, hh, w, g, r, k, sd) = (self.n, self.h, self.w, self.g, self.r, self.k, h(0, &[&[1], r0], &[], 64));
        let (sd0, x) = (stream(1, &sd, &[0], 64), stream(1, &sd, &[1], 64 + n.div_ceil(8) + 46 * n));
        let (t, o) = (self.expand(&sd0, &[])?, self.order(&x[64 + n.div_ceil(8)..]));
        // A row holds z on B_2; x and z elsewhere, after the signed permutation; the functional.
        let row = |i: usize| {
            let e = unit(k, i);
            let a = self.places(&e, &t[i]);
            let (u, v) = self.xz(&o.iter().map(|&s| if x[64 + s / 8] >> s % 8 & 1 == 1 { neg(a[s]) } else { a[s] }).collect::<Vec<_>>());
            [&t[i][k..r], &u, &e[hh..], &v, &t[i][hh..k], &t[i][r..]].concat()
        };
        let mut c = M::of(k, w + 2 * k + 1, row);
        if c.clear(w, false).len() < w {
            return None;
        }
        let (o, mut c) =
            (M::of(g, c.c, |i| if i < w { c[i].to_vec() } else { row(hh + i) }), M::of(hh, 2 * k + 1, move |i| c[w + i][w..].to_vec()));
        drop(t);
        let q = c.clear(k, true);
        if q.len() < hh {
            return None;
        }
        let f = rest(&q, k);
        let part = |y: &[u8]| [&pick(&y[k..], &f), &pick(y, &f), &y[2 * k..]].concat();
        let (ba, mut y) = (M::of(hh, g + 1, |i| part(&c[i])), M::of(g, g + 1, |i| part(&o[i][w..])));
        y.add(&M::of(g, hh, |i| negs(&pick(&o[i][w..], &q))), &ba, 0);
        let (a, mut m) = (M::of(hh, w, |i| ba[i][w..g].to_vec()), M::of(hh, hh, |i| pick(&c[i][k..], &q)));
        m.add(&a, &M::of(hh, w, |i| ba[i][..w].to_vec()).t(), 0);
        let mut ga = M::of(g, 2 * g, |i| [&y[i][..w], &unit(g, i)[w..], &negs(&y[i][w..g]), &negs(&o[i][..w])].concat());
        y.clear(g, true);
        let at = a.mul(&M::of(w, 1, |i| vec![neg(y[w + i][g])]));
        let pk = [
            &[1, unsafe { BYTE }],
            &sd0[..],
            &write(
                k,
                &q,
                &[
                    m.tri(hh, 0, 1),
                    (0..hh).flat_map(|i| &ba[i][..g]).copied().collect(),
                    (0..r).map(|i| if i < hh { (ba[i][g] + at[i][0]) % p() as u8 } else { y[(i - hh + w) % g][g] }).collect(),
                ]
                .concat(),
            ),
        ]
        .concat();
        let m = self.mark(&mut ga, 2)?;
        let sk = [&pk, &x[..64], &write(g, &m, &ga.tri(g, g, 1))].concat();
        Some((pk, sk))
    }
    /// The codes C_1 and C_0, with the message in the functional of C_0, and the list of J, I and the complement of J.
    fn sides(&self, pk: &[u8], id: &[u8], key: &[u8]) -> Option<([M; 2], Vec<usize>)> {
        let x = stream(3, id, key, 92 * self.n);
        let j = self.order(&x);
        Some((
            [self.s1(pk)?, self.expand(&pk[2..66], key)?],
            [&j[..self.h], &self.order(&x[46 * self.n..])[..self.h], &j[self.h..]].concat(),
        ))
    }
    /// A basis of C(a), followed by a vector of C + theta that vanishes on the same positions: their (x, 0 or 1), and their
    /// components in B_1, B_2 with the functional.
    fn cut(&self, t: &M, a: &[usize]) -> Option<(M, M)> {
        let (h, w, k, r, mut on) = (self.h, self.w, self.k, self.r, vec![0; self.r + 1]);
        for s in a {
            on[s / 2] += 1 + s % 2
        }
        let (keep, cond): (Vec<usize>, Vec<usize>) =
            ((0..=r).filter(|&i| i >= h || on[i] > 0).collect(), (0..h).filter(|&i| on[i] < 3).collect());
        let x = M::of(cond.len(), keep.len(), |i| {
            let (i, mut y) = (cond[i], t[cond[i]].to_vec());
            y[i] = [0, 2, neg(2)][on[i]];
            y[r] = neg(y[r]);
            pick(&y, &keep)
        })
        .kernel();
        if x.r != self.g + 1 {
            return None;
        }
        let z = x.mul(&M::of(x.c, self.g + 1, |i| t[keep[i]][h..].to_vec()));
        let x = M::of(x.r, r + 1, |i| {
            let mut y = vec![0; r + 1];
            for (j, a) in keep.iter().zip(&x[i]) {
                y[*j] = *a
            }
            y
        });
        let b = M::of(x.r, 2 * self.g + 1, |i| [&x[i][h..k], &z[i][..w], &x[i][k..r], &z[i][w..]].concat());
        Some((x, b))
    }
    /// A pair of second blocks and the difference of their functionals, in the coordinates for V (gram = 0) or Gamma (gram = 1).
    fn vector(&self, a: &[u8], b: &[u8], gram: usize) -> Vec<u8> {
        let (w, g) = (self.w, self.g);
        [&a[..w], &b[..w], &[a, b][gram][w..g], &negs(&[b, a][gram][w..g]), &[(a[g] + neg(b[g])) % p() as u8]].concat()
    }
    /// The coefficients in both bases of the pairs that agree on B_1, and rows (components in B_2, functional, unit vector).
    fn glue(&self, a: &M, b: &M, gram: usize) -> Option<([M; 2], M)> {
        let g = self.g;
        let q = M::of(2 * g + 1 - gram, g, |i| {
            if i < g {
                a[i][..g].to_vec()
            } else if i < 2 * g {
                negs(&b[i - g][..g])
            } else {
                (0..g).map(|j| (a[g][j] + neg(b[g][j])) % p() as u8).collect()
            }
        })
        .t()
        .kernel();
        if q.r + gram != g + 1 {
            return None;
        }
        let q = [0, g].map(|o| M::of(q.r, g + 1, |i| [&q[i][o..o + g], &[(i == g) as u8]].concat()));
        let v = [0, 1].map(|s| q[s].mul(&M::of(g + 1, g + 1, |i| [a, b][s][i][g..].to_vec())));
        let v = M::of(q[0].r, 2 * g + 1 + q[0].r, |i| [self.vector(&v[0][i], &v[1][i], gram), unit(q[0].r, i)].concat());
        Some((q, v))
    }
    /// Where the first and the second object of a ciphertext end.
    fn lens(&self) -> [usize; 2] {
        let g = self.g;
        [size(2 * g, g * (g + 2)), size(2 * g, g * (g + 2)) + size(g, g * (g + 3) / 2)]
    }
    /// Enc(pk, K).
    fn enc(&self, pk: &[u8], id: &[u8], key: &[u8]) -> Option<Vec<u8>> {
        let ((t, o), g, hh) = (self.sides(pk, id, key)?, self.g, self.h);
        let c = [self.cut(&t[0], &o[..hh])?, self.cut(&t[1], &o[hh..2 * hh])?, self.cut(&t[0], &o[2 * hh..])?];
        let ((_, mut v), (_, mut s)) = (self.glue(&c[0].1, &c[1].1, 0)?, self.glue(&c[0].1, &c[2].1, 1)?);
        v.r = g;
        let piv = v.clear(2 * g, true);
        if piv.len() < g {
            return None;
        }
        let mut last = M::of(1, v.c, |_| v[g].to_vec());
        last.add(&M::of(1, g, |_| negs(&pick(&v[g], &piv))), &v, 0);
        v.r += 1;
        v[g].copy_from_slice(&last[0]);
        let (m, f) = (self.mark(&mut s, 1)?, rest(&piv, 2 * g + 1));
        Some(
            [
                write(2 * g, &piv, &(0..=g).flat_map(|i| pick(&v[i], &f)).take(g * (g + 2)).collect::<Vec<_>>()),
                write(g, &m, &[s.tri(g, g, 0), (0..g).map(|i| s[i][2 * g]).collect()].concat()),
                h(12, &[id, key], &[], TAU),
            ]
            .concat(),
        )
    }
    /// Decodes the two objects of a ciphertext.
    fn head(&self, ct: &[u8]) -> Option<[M; 2]> {
        let g = self.g;
        let (q, x) = read(ct, 2 * g, g * (g + 2))?;
        if q.len() != g {
            return None;
        }
        let f = rest(&q, 2 * g + 1);
        let v = M::of(g + 1, 2 * g + 1, |i| {
            let mut y = unit(2 * g + 1, *q.get(i).unwrap_or(&!0));
            for (j, a) in f.iter().zip(&x[i * (g + 1)..g * (g + 2)]) {
                y[*j] = *a
            }
            y
        });
        if (0..g).any(|i| v[i][..q[i]].iter().any(|&a| a > 0)) {
            return None;
        }
        Some([v, self.unmark(&ct[self.lens()[0]..], 1)?])
    }
    /// The candidate, if any, of each of the 15 systems.
    fn dec(&self, ga: &M, [v, s]: &[M; 2]) -> Vec<Option<Vec<u8>>> {
        let (w, g, ka, mut u) = (self.w, self.g, self.ka, vec![]);
        let mut b = M::of(g, 2 * g, |i| [&ga[i][..w], &ga[i][g..g + w], &ga[i][w..g], &ga[i][g + w..2 * g]].concat());
        assert!(b.clear(g, true).len() == g);
        let b = M::of(g + 1, g, |i| [&s[i][..w], &negs(&s[i][g + w..2 * g])].concat()).mul(&M::of(g, g, |i| b[i][g..].to_vec()));
        let gm = M::of(g + 1, 2 * g + 1, |i| [&s[i][w..g], &b[i][..w], &s[i][g..g + w], &b[i][w..], &s[i][2 * g..]].concat());
        let f = [ga, &gm].map(|a| v.mul(&M::of(g + 1, 2 * g, |i| [&a[i][g..2 * g], &a[i][..g]].concat()).t()));
        for k in 0..4 {
            let (a, f) = ([v, v, ga, &gm][k], if k < 2 { f[k].clone() } else { f[k - 2].t() });
            let mut x = M::of(g, g + ka + 1, |i| {
                [&f[i][..g], &a[i][w..w + ka], &[(a[i][2 * g] + if k < 2 { neg(f[i][g]) } else { f[i][g] }) % p() as u8]].concat()
            });
            let r = x.clear(g, false).len();
            u.push((r..g).map(|i| x[i][g..].to_vec()).collect::<Vec<_>>())
        }
        (1..16)
            .map(|m| {
                let y: Vec<_> = (0..4).filter(|k| m >> k & 1 == 1).flat_map(|k| &u[k]).collect();
                let mut y = M::of(y.len(), ka + 1, |i| y[i].clone());
                if !y.clear(ka + 1, true).into_iter().eq(0..ka) {
                    return None;
                }
                Some(write(0, &[], &(0..ka).map(|i| y[i][ka]).collect::<Vec<_>>()))
            })
            .collect()
    }
    /// The key; whether the ciphertext is accepted; whether a candidate has its tag; and what each of the 15 systems gave.
    fn decaps(&self, sk: &[u8], ct: &[u8]) -> (Vec<u8>, bool, bool, String) {
        let ((pk, z), at) = (sk.split_at(sk.len() - 64 - size(self.g, self.g * (self.g - 1) / 2)), self.lens()[1]);
        let long = h(7, &[], &pieces(8, &[], pk), 64);
        let id = &long[..32];
        let (all, fits) = (self.head(ct).map_or(vec![], |v| self.dec(&self.unmark(&z[64..], 0).unwrap(), &v)), |k: &Vec<u8>| {
            h(12, &[id, k], &[], TAU) == ct[at..]
        });
        let sets = all.iter().map(|k| k.as_ref().map_or('-', |k| if fits(k) { 'K' } else { 'o' })).collect();
        let key = all.into_iter().flatten().find(fits);
        let found = key.is_some();
        let key = key.unwrap_or(vec![0; self.ka / 3 * 2]);
        let ok = self.enc(pk, id, &key).is_some_and(|x| x == ct) && found;
        (h(5 - ok as u8, &[id, if ok { &key } else { &z[..64] }], &h(11, &[&long], &pieces(16, id, ct), 272), 64), ok, found, sets)
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let x: Vec<usize> = a[1..].iter().map(|x| x.parse().unwrap()).collect();
    unsafe { (P, BYTE) = (x[0] as u32, x[5] as u8) }
    let (n, w, hex) = (x[1], x[2], |x: &[u8]| x.iter().map(|b| format!("{b:02x}")).collect::<String>());
    let s = S {
        n,
        h: n / 2,
        w,
        g: 2 * w,
        r: n / 2 + 2 * w,
        k: n / 2 + w,
        al: (1..p()).find(|a| a * a % p() == p() - 1).unwrap(),
        ka: x[3],
        slack: std::env::var("SLACK").map_or(4096, |x| x.parse().unwrap()),
    };
    let (r, head) = ([&(x[4] as u64).to_le_bytes()[..], &[0; 56]].concat(), a[1..7].join(" "));
    let Some((pk, sk)) = s.keygen(&r) else { return println!("set {head} {} stop", s.slack) };
    let long = h(7, &[], &pieces(8, &[], &pk), 64);
    let (id, c) = (&long[..32], p().pow(3));
    let key =
        write(0, &[], &threes(&stream(1, &h(0, &[&[2], &r, &h(6, &[&[0; 32], id], &[], 32)], &[], 64), &[1], 544), 65536 / c * c)[..s.ka]);
    let Some(ct) = s.enc(&pk, id, &key) else { return println!("set {head} {} stop", s.slack) };
    let out = h(4, &[id, &key], &h(11, &[&long], &pieces(16, id, &ct), 272), 64);
    let got = s.decaps(&sk, &ct);
    println!(
        "set {head} {} lengths {} {} {} id {} sk {} ct {} key {} read {} equal {} sets {}",
        s.slack,
        pk.len(),
        sk.len(),
        ct.len(),
        hex(&id[..8]),
        hex(&shake(sk.clone(), 8)),
        hex(&shake(ct.clone(), 8)),
        hex(&out[..8]),
        hex(&got.0[..8]),
        got.1 && got.0 == out,
        got.3
    );
    // Flips one bit, in turn in the first object, the second object, the tag, the symbols for tau-bar and the two bit lists.
    let [l0, l1] = s.lens();
    for (j, c) in stream(20, &r, &[], 4 * x.get(6).unwrap_or(&0)).chunks(4).enumerate() {
        let ([from, to], mut bad) =
            ([[0, l0], [l0, l1], [l1, l1 + TAU], [l0 - s.g / 2, l0], [l0, l0 + s.g.div_ceil(8)], [0, s.g.div_ceil(4)]][j % 6], ct.clone());
        let (at, bit) = (from + (c[0] as usize + 256 * c[1] as usize + 65536 * c[2] as usize) % (to - from), 1 << c[3] % 8);
        bad[at] ^= bit;
        let got = s.decaps(&sk, &bad);
        println!("xor {at} {bit} read {} accepted {} candidate {}", hex(&got.0[..8]), got.1, got.2)
    }
}
