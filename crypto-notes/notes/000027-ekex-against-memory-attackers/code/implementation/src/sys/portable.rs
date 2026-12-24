//! The kernels in plain Rust. They define what the vector kernels compute.
use super::{Base, Mat, Packed, Rows};
pub(crate) const BACKEND: &str = "portable";

impl Packed {
    pub(crate) fn set(&mut self, Rows(b, rows, from): Rows, columns: usize) {
        (self.inner, self.columns) = (rows.len(), columns);
        self.m.shape(rows.len(), columns);
        for (i, r) in rows.iter().enumerate() {
            self.m.row_mut(i)[..columns].copy_from_slice(&b.row(*r as usize)[from..from + columns]);
        }
    }
    /// out[rows[i]] = base[i] + a[i] self, or minus, mod p.
    pub(crate) fn product(&mut self, p: u8, minus: bool, Rows(a, arows, from): Rows, base: Base, out: &mut Mat, rows: &[u32]) {
        self.work += (rows.len() * self.inner * self.columns) as u64;
        let (p, n) = (p as u32, self.columns);
        let inverse = (1u64 << 32) / p as u64 + 1;
        let reduce = |x: u32| x - ((x as u64 * inverse) >> 32) as u32 * p;
        for (i, r) in rows.iter().enumerate() {
            let mut sum = vec![0u32; n];
            for (l, x) in a.row(arows[i] as usize)[from..from + self.inner].iter().enumerate() {
                sum.iter_mut().zip(self.m.row(l)).for_each(|(s, y)| *s += *x as u32 * *y as u32);
            }
            let start = match base {
                Base::Zero => vec![0; n],
                Base::Same => out.row(*r as usize)[..n].to_vec(),
                Base::Other(m, at) => m.row(at[i] as usize)[..n].to_vec(),
            };
            for ((o, s), c) in out.row_mut(*r as usize).iter_mut().zip(sum).zip(start) {
                *o = reduce(c as u32 + if minus { p - reduce(s) } else { s }) as u8;
            }
        }
    }
}
/// out[rows[j]][i] = a[arows[i]][j]; zeros follow up to a multiple of 64.
pub(crate) fn transpose(a: &Mat, arows: &[u32], out: &mut Mat, rows: &[u32]) {
    for (j, r) in rows.iter().enumerate() {
        let o = out.row_mut(*r as usize);
        o[arows.len()..arows.len().next_multiple_of(64)].fill(0);
        o.iter_mut().zip(arows).for_each(|(o, i)| *o = a.row(*i as usize)[j]);
    }
}
/// The integer inner product; entries are under 128.
pub(crate) fn dot(x: &[u8], y: &[u8]) -> u32 {
    assert!(x.len() == y.len());
    x.iter().zip(y).map(|(a, b)| *a as u32 * *b as u32).sum()
}
/// Rows of symbols as bytes: eight symbols are one number in base p.
pub(crate) struct Codec(u64, usize);
impl Codec {
    pub(crate) fn new(p: u8, bits: usize) -> Codec {
        Codec(p as u64, bits)
    }
    /// 'out' has the length of the encoded row.
    pub(crate) fn encode(&self, x: &[u8], out: &mut [u8]) {
        let (mut held, mut count, mut out) = (0u64, 0, out.iter_mut());
        for c in x.chunks(8) {
            (held, count) = (held | c.iter().rev().fold(0, |s, x| s * self.0 + *x as u64) << count, count + self.1);
            while count >= 8 {
                (*out.next().unwrap(), held, count) = (held as u8, held >> 8, count - 8);
            }
        }
        out.for_each(|o| *o = held as u8);
    }
    /// Fills x, whose length is a multiple of 64, reading zeros after the end. False if a number is out of range.
    pub(crate) fn decode(&self, bytes: &[u8], x: &mut [u8]) -> bool {
        let (mut held, mut count, mut bytes, mut over) = (0u64, 0, bytes.iter(), 0);
        let inverse = (u64::MAX / self.0 + 1) as u128;
        for c in x.chunks_mut(8) {
            while count < self.1 {
                (held, count) = (held | (*bytes.next().unwrap_or(&0) as u64) << count, count + 8);
            }
            let mut group = held & ((1 << self.1) - 1);
            (held, count) = (held >> self.1, count - self.1);
            for x in c {
                let rest = ((group as u128 * inverse) >> 64) as u64;
                (*x, group) = ((group - rest * self.0) as u8, rest);
            }
            over |= group;
        }
        over == 0
    }
}
/// Bit j says that x[j] d mod 65536 is under the limit.
pub(crate) fn low_products(x: &[u16; 64], d: u16, limit: u16) -> u64 {
    (0..64).fold(0, |s, j| s | ((x[j].wrapping_mul(d) < limit) as u64) << j)
}
/// x[j] = floor(x[j] d / 65536)
pub(crate) fn high_products(x: &mut [u16; 64], d: u16) {
    *x = x.map(|x| ((x as u32 * d as u32) >> 16) as u16)
}
fn reduce16(p: u8) -> impl Fn(u16) -> u16 {
    let (p, inverse) = (p as u16, 65536 / p as u32);
    move |x| {
        let r = x - ((x as u32 * inverse) >> 16) as u16 * p;
        r.min(r.wrapping_sub(p))
    }
}
/// x -= x[j] y mod p for every row x.
pub(crate) fn eliminate(p: u8, rows: &mut [[u16; 64]], j: usize, y: &[u16; 64]) {
    let reduce = reduce16(p);
    for x in rows {
        let c = p as u16 - x[j];
        x.iter_mut().zip(y).for_each(|(x, y)| *x = reduce(*x + c * y));
    }
}
/// x += c y mod p
pub(crate) fn add_multiple(p: u8, x: &mut [u8], c: u8, y: &[u8]) {
    let (reduce, c) = (reduce16(p), core::hint::black_box(c));
    x.iter_mut().zip(y).for_each(|(x, y)| *x = reduce(*x as u16 + c as u16 * *y as u16) as u8)
}
/// For each (i, j, mask) in turn, swaps rows[i] and rows[j] of m if the mask is all ones.
pub(crate) fn route(m: &mut Mat, rows: &[u32], columns: usize, swaps: &[[u32; 3]], _: &mut Mat) {
    for [i, j, mask] in swaps {
        let (i, j) = (rows[*i as usize] as usize, rows[*j as usize] as usize);
        let d: Vec<u8> = m.row(i)[..columns].iter().zip(m.row(j)).map(|(x, y)| (x ^ y) & *mask as u8).collect();
        [i, j].into_iter().for_each(|i| m.row_mut(i).iter_mut().zip(&d).for_each(|(x, d)| *x ^= d));
    }
}
/// Keccak-f on eight states; a[j][l] is word j of state l.
pub(crate) fn keccak8(a: &mut [[u64; 8]; 25]) {
    use {crate::scheme::keccak::*, core::array::from_fn as lanes};
    let mut b = *a;
    for rc in RC {
        let c: [[u64; 8]; 5] = lanes(|x| lanes(|l| a[x][l] ^ a[x + 5][l] ^ a[x + 10][l] ^ a[x + 15][l] ^ a[x + 20][l]));
        let d: [[u64; 8]; 5] = lanes(|x| lanes(|l| c[(x + 4) % 5][l] ^ c[(x + 1) % 5][l].rotate_left(1)));
        for y in 0..5 {
            for x in 0..5 {
                b[y + 5 * ((2 * x + 3 * y) % 5)] = lanes(|l| (a[x + 5 * y][l] ^ d[x][l]).rotate_left(TURN[x + 5 * y]));
            }
        }
        for y in (0..25).step_by(5) {
            for x in 0..5 {
                a[x + y] = lanes(|l| b[x + y][l] ^ !b[(x + 1) % 5 + y][l] & b[(x + 2) % 5 + y][l]);
            }
        }
        a[0] = a[0].map(|x| x ^ rc);
    }
}
/// a[first+j][l] ^= the word at byte at + 8j + l step, for j < count.
pub(crate) fn absorb8(a: &mut [[u64; 8]; 25], first: usize, count: usize, data: &[u8], at: usize, step: usize) {
    for j in 0..count {
        for l in 0..8 {
            a[first + j][l] ^= u64::from_le_bytes(data[at + 8 * j + l * step..][..8].try_into().unwrap());
        }
    }
}
