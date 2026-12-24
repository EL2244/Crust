//! Matrices over the field. Branches and addresses depend only on sizes, except as stated at `clear`.
use crate::field::{zero, Field};
use crate::sys::{add_multiple, hide, product};
use std::ops::{Index, IndexMut, Range};

/// The number of further rows searched for a pivot. For uniform entries the search fails with probability 37^-81.
const SPARE: usize = 80;
const PANEL: usize = 256;
pub const NONE: u16 = u16::MAX;

/// A matrix with r rows and c columns. The padding at the end of each row is always 0.
#[derive(Clone)]
pub struct Mat {
    pub r: usize,
    pub c: usize,
    step: usize,
    d: Vec<u8>,
}
impl Index<usize> for Mat {
    type Output = [u8];
    fn index(&self, i: usize) -> &[u8] {
        &self.d[i * self.step..][..self.c]
    }
}
impl IndexMut<usize> for Mat {
    fn index_mut(&mut self, i: usize) -> &mut [u8] {
        &mut self.d[i * self.step..][..self.c]
    }
}
pub fn unit(n: usize, i: usize) -> Vec<u8> {
    let mut x = vec![0; n];
    x.get_mut(i).into_iter().for_each(|x| *x = 1);
    x
}
pub fn pick(y: &[u8], at: &[usize]) -> Vec<u8> {
    at.iter().map(|&j| y[j]).collect()
}
impl Mat {
    pub fn new(r: usize, c: usize) -> Mat {
        let step = 64 * (c.div_ceil(64) | 1);
        Mat { r, c, step, d: vec![0; r * step + 128] }
    }
    pub fn of<T: AsRef<[u8]>>(r: usize, c: usize, mut row: impl FnMut(usize) -> T) -> Mat {
        let mut m = Mat::new(r, c);
        (0..r).for_each(|i| m[i].copy_from_slice(row(i).as_ref()));
        m
    }
    pub fn part(&self, rows: Range<usize>, columns: Range<usize>) -> Mat {
        Mat::of(rows.len(), columns.len(), |i| &self[rows.start + i][columns.clone()])
    }
    /// The transpose of some rows, with room for more columns.
    pub fn turned(&self, rows: Range<usize>, more: usize) -> Mat {
        let mut m = Mat::new(self.c, rows.len() + more);
        for (i0, j0) in rows.clone().step_by(64).flat_map(|i| (0..self.c).step_by(64).map(move |j| (i, j))) {
            for j in j0..self.c.min(j0 + 64) {
                (i0..rows.end.min(i0 + 64)).zip(&mut m[j][i0 - rows.start..]).for_each(|(i, x)| *x = self.d[i * self.step + j])
            }
        }
        m
    }
    pub fn t(&self) -> Mat {
        self.turned(0..self.r, 0)
    }
    /// Adds or subtracts a * b in the rows from `at` on, in the groups of 64 columns that cover `columns`; b starts at row `from`.
    fn add(&mut self, f: Field, minus: bool, at: usize, a: &Mat, (b, from): (&Mat, usize), columns: Range<usize>) {
        let (j, step) = (columns.start / 64 * 64, self.step);
        assert!(at + a.r <= self.r && from + a.c <= b.r && columns.end <= self.c && self.c == b.c);
        let size = [a.r, a.c, columns.end.next_multiple_of(64) - j];
        product(
            f.p,
            minus,
            (&mut self.d[(at * step + j).min(self.r * step)..], step),
            (&a.d, a.step),
            (&b.d[from * step + j..], step),
            size,
        )
    }
    pub fn plus(mut self, f: Field, minus: bool, a: &Mat, b: &Mat) -> Mat {
        self.add(f, minus, 0, a, (b, 0), 0..b.c);
        self
    }
    /// Adds to the rows from `at` on the linear combinations of later rows with the coefficients a.
    pub fn mix(&mut self, f: Field, at: usize, a: &Mat) {
        let mut top = self.part(at..at + a.r, 0..self.c);
        top.add(f, false, 0, a, (self, at + a.r), 0..self.c);
        (0..a.r).for_each(|i| self[at + i].copy_from_slice(&top[i]))
    }
    pub fn times(&self, f: Field, b: &Mat) -> Mat {
        Mat::new(self.r, b.c).plus(f, false, self, b)
    }
    /// Echelon form on `columns` with pivots from `rows`, which must be 0 on all earlier columns. Clears later rows, and earlier ones
    /// if `up`. Branches on whether a column has a pivot, so a missing pivot must be public or cause an abort. The rows before late.0
    /// must be 0 from column late.1 on.
    pub fn clear(&mut self, f: Field, rows: Range<usize>, columns: Range<usize>, up: bool, late: (usize, usize)) -> Option<Vec<usize>> {
        let mut piv = vec![];
        for j0 in columns.clone().step_by(PANEL) {
            let (r, b, mut k) = (rows.start + piv.len(), PANEL.min(columns.end - j0), 0);
            let t = (rows.end - r).min(b + SPARE);
            let mut w = Mat::of(t, b + t, |i| [&self[r + i][j0..j0 + b], &unit(t, i)].concat());
            for j in 0..b {
                if k == t {
                    break;
                }
                let last = t.min(k + 1 + SPARE);
                let mut y = w[k][j..b + last].to_vec();
                for i in k + 1..last {
                    let on = zero(y[0] as usize);
                    y.iter_mut().zip(&w[i][j..]).for_each(|(y, x)| *y = f.add(*y, x & on))
                }
                if hide(y[0] as usize) == 0 {
                    (r + last == rows.end).then_some(())?;
                    continue;
                }
                let y = f.times(f.inverse(y[0]), &y);
                for i in 0..t {
                    let c = f.p - w[i][j];
                    add_multiple(f.p, &mut w[i][j..], c, &y)
                }
                w[k][j..b + last].copy_from_slice(&y);
                piv.push(j0 + j);
                k += 1
            }
            if k == 0 {
                continue;
            }
            let (mut top, wide) = (Mat::new(k, self.c), j0..if r + t > late.0 { self.c } else { late.1 });
            top.add(f, false, 0, &w.part(0..k, b..b + t), (self, r), wide.clone());
            for other in [0..r * up as usize, r + k..self.r] {
                let l = Mat::of(other.len(), k, |i| pick(&self[other.start + i], &piv[piv.len() - k..]));
                self.add(f, true, other.start, &l, (&top, 0), wide.clone())
            }
            (0..k).for_each(|i| self[r + i].copy_from_slice(&top[i]))
        }
        Some(piv)
    }
    /// The same, where every column must have a pivot.
    pub fn solve(&mut self, f: Field, rows: Range<usize>, columns: Range<usize>, up: bool, late: (usize, usize)) -> Option<()> {
        (columns.len() == self.clear(f, rows, columns, up, late)?.len()).then_some(())
    }
    /// Elimination that is correct for every rank and does not branch on entries. Rows never move. Each of the first `top` rows gets a
    /// pivot among the first `lim` columns, or NONE if it depends on earlier rows there. All later rows are cleared.
    pub fn exact(&mut self, f: Field, top: usize, lim: usize) -> Vec<u16> {
        let mut piv = vec![NONE; top];
        for i in (0..top).step_by(PANEL) {
            let end = top.min(i + PANEL);
            self.jordan(f, i..end, lim, &mut piv);
            self.sweep(f, end..self.r, i..end, lim, &piv)
        }
        piv
    }
    fn jordan(&mut self, f: Field, rows: Range<usize>, lim: usize, piv: &mut [u16]) {
        let (a, b) = (rows.start..(rows.start + rows.end) / 2, (rows.start + rows.end) / 2..rows.end);
        if rows.len() > 8 {
            self.jordan(f, a.clone(), lim, piv);
            self.sweep(f, b.clone(), a.clone(), lim, piv);
            self.jordan(f, b.clone(), lim, piv);
            return self.sweep(f, a, b, lim, piv);
        }
        for i in rows.clone() {
            let first = self[i][..lim].iter().zip(0u16..).fold(NONE, |m, (&x, j)| m.min(j | ((x as i16 - 1) >> 15) as u16));
            piv[i] = hide(first as usize) as u16;
            let hot: Vec<u8> = (0..lim as u16).map(|j| (((j ^ piv[i]) as i32 - 1) >> 31) as u8).collect();
            let at = |row: &[u8]| row.iter().zip(&hot).fold(0, |s, (x, m)| s | x & m);
            let y = f.times(f.inverse(at(&self[i])) | zero((piv[i] ^ NONE) as usize) & 1, &self[i]);
            for k in rows.clone() {
                let c = f.p - at(&self[k]);
                add_multiple(f.p, &mut self[k], c, &y)
            }
            self[i].copy_from_slice(&y)
        }
    }
    /// Reduces `rows` by the rows `by`. The entries in the secret pivot columns are selected by a product with unit vectors.
    fn sweep(&mut self, f: Field, rows: Range<usize>, by: Range<usize>, lim: usize, piv: &[u16]) {
        let mut units = Mat::new(lim, by.len());
        for j in 0..lim {
            units[j].iter_mut().zip(&piv[by.clone()]).for_each(|(x, p)| *x = (((j as u16 ^ p) as u32).wrapping_sub(1) >> 31) as u8)
        }
        let (l, top) = (self.part(rows.clone(), 0..lim).times(f, &units), self.part(by, 0..self.c));
        self.add(f, true, rows.start, &l, (&top, 0), 0..self.c)
    }
}

/// An order of the positions, stored as the conditional swaps of a bitonic sorting network.
pub struct Order(Vec<(u16, u16, u8)>, usize);
impl Order {
    /// Orders the positions by decreasing big-endian integer of l <= 46 bytes, and in a tie by decreasing index.
    pub fn new(x: &[u8], l: usize) -> Order {
        let key = |(i, x): (u16, &[u8])| -> [u64; 6] {
            let x = [x, &i.to_be_bytes(), &[0; 46][l..]].concat();
            std::array::from_fn(|j| u64::from_be_bytes(x[8 * j..][..8].try_into().unwrap()))
        };
        let (mut keys, mut o) = ((0..).zip(x.chunks(l)).map(key).collect::<Vec<_>>(), Order(vec![], x.len() / l));
        o.sort(&mut keys, 0, o.1, 1);
        o
    }
    /// Sorts in increasing order if `flip` is 0, and in decreasing order if it is 1.
    fn sort(&mut self, keys: &mut [[u64; 6]], at: usize, n: usize, flip: usize) {
        if n > 1 {
            self.sort(keys, at, n / 2, 1 - flip);
            self.sort(keys, at + n / 2, n - n / 2, flip);
            self.merge(keys, at, n, flip)
        }
    }
    fn merge(&mut self, keys: &mut [[u64; 6]], at: usize, n: usize, flip: usize) {
        if n > 1 {
            let half = n.next_power_of_two() / 2;
            for i in at..at + n - half {
                let (i, j) = (i + half * flip, i + half - half * flip);
                let borrow = (0..6).rfold(0, |b, l| (keys[j][l] as u128).wrapping_sub(keys[i][l] as u128 + b) >> 127);
                let swap = hide(borrow as usize).wrapping_neg() as u64;
                for l in 0..6 {
                    let d = (keys[i][l] ^ keys[j][l]) & swap;
                    (keys[i][l], keys[j][l]) = (keys[i][l] ^ d, keys[j][l] ^ d)
                }
                self.0.push((i as u16, j as u16, swap as u8))
            }
            self.merge(keys, at, half, flip);
            self.merge(keys, at + half, n - half, flip)
        }
    }
    /// A mask for each position, set on the first half of the order.
    pub fn half(&self) -> Vec<u8> {
        let mut x = [vec![255; self.1 / 2], vec![0; self.1 / 2]].concat();
        for (a, b, on) in self.0.iter().rev().map(|x| (x.0 as usize, x.1 as usize, x.2)) {
            let d = (x[a] ^ x[b]) & on;
            (x[a], x[b]) = (x[a] ^ d, x[b] ^ d)
        }
        x
    }
    /// Moves the row of the i-th position of the order to row i. Further rows do not move.
    pub fn route(&self, mut m: Mat) -> Mat {
        let mut strip = vec![[0; 128]; self.1];
        for j in (0..m.c).step_by(128) {
            let l = 128.min(m.c - j);
            strip.iter_mut().enumerate().for_each(|(i, s)| s[..l].copy_from_slice(&m[i][j..j + l]));
            for &(a, b, on) in &self.0 {
                let [a, b] = strip.get_disjoint_mut([a as usize, b as usize]).unwrap();
                a.iter_mut().zip(b).for_each(|(x, y)| (*x, *y) = (*x ^ (*x ^ *y) & on, *y ^ (*x ^ *y) & on))
            }
            strip.iter().enumerate().for_each(|(i, s)| m[i][j..j + l].copy_from_slice(&s[..l]))
        }
        m
    }
}
