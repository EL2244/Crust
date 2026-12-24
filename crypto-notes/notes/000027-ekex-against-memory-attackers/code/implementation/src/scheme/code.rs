//! Rows of symbols, a sorting network, elimination and frames.
use super::{field::*, params::*};
use crate::sys::{self, transpose, Base, Mat, Packed, Rows};
use crate::Error;

pub(crate) fn range(a: usize, b: usize) -> Vec<u32> {
    (a as u32..b as u32).collect()
}
pub(crate) fn put_row(par: &Params, x: &[u8], out: &mut Vec<u8>) {
    let at = out.len();
    out.resize(at + par.row_bytes(x.len()), 0);
    par.codec.encode(x, &mut out[at..]);
}
/// Reads a row of l symbols into x, which has room up to a multiple of 64, and returns the bytes after it.
pub(crate) fn get_row<'a>(par: &Params, bytes: &'a [u8], x: &mut [u8], l: usize) -> Result<&'a [u8], Error> {
    let ((row, rest), x) = (bytes.split_at(par.row_bytes(l)), &mut x[..l.next_multiple_of(64)]);
    let good = par.codec.decode(row, x) && x[l..].iter().fold(0, |s, x| s | x) == 0;
    good.then_some(rest).ok_or(Error::Malformed)
}

/// The rows of a code that was received. For the samples, pivots and others say which rows of the noise enter the product.
#[derive(Default)]
pub(crate) struct Received {
    pub m: Mat,
    pub pivots: Vec<u32>,
    pub others: Vec<u32>,
}

/// A bitonic network that sorts the keys, which are under 2^31, and notes its swaps; 'flip' = 1 turns the order round.
pub(super) fn sort(keys: &mut [u32], at: usize, n: usize, flip: usize, swaps: &mut Vec<[u32; 3]>) {
    if n > 1 {
        sort(keys, at, n / 2, 1 - flip, swaps);
        sort(keys, at + n / 2, n - n / 2, flip, swaps);
        merge(keys, at, n, flip, swaps);
    }
}
/// The same for keys that first run against the order and then with it.
fn merge(keys: &mut [u32], at: usize, n: usize, flip: usize, swaps: &mut Vec<[u32; 3]>) {
    if n > 1 {
        let half = n.next_power_of_two() / 2;
        for i in at..at + n - half {
            let (i, j) = (i + half * flip, i + half - half * flip);
            let swap = (keys[j].wrapping_sub(keys[i]) as i32 >> 31) as u32;
            let d = (keys[i] ^ keys[j]) & swap;
            (keys[i], keys[j]) = (keys[i] ^ d, keys[j] ^ d);
            swaps.push([i as u32, j as u32, swap]);
        }
        merge(keys, at, half, flip, swaps);
        merge(keys, at + half, n - half, flip, swaps);
    }
}

/// Memory that is reused from message to message.
#[derive(Default)]
pub(crate) struct Work {
    pub b: Packed,
    pub a: [Mat; 7],
    pub swaps: Vec<[u32; 3]>,
}
impl Drop for Work {
    fn drop(&mut self) {
        self.swaps.resize(self.swaps.capacity(), [0; 3]);
        sys::wipe(&mut self.swaps)
    }
}
impl Work {
    /// Row operations that turn column j < d of g into the unit vector of row sp+j; they are stored in place of these columns.
    /// If an entry to be inverted is zero, one of the first sp rows is added first. No address or branch depends on g.
    pub(super) fn invert(f: Field, b: &mut Packed, g: &mut Mat, side: &mut Mat, sp: usize, d: usize) -> Result<(), Error> {
        let (m, all, mut failed) = (d + sp, range(0, d + sp), 0);
        side.shape(m, 64);
        for c0 in (0..d).step_by(64) {
            let w = 64.min(d - c0);
            let (spare, block) = (&all[..sp], &all[sp + c0..sp + c0 + w]);
            let mut panel: Vec<[u16; 64]> =
                spare.iter().chain(block).map(|i| g.row(*i as usize)[c0..].first_chunk().unwrap().map(u16::from)).collect();
            for j in 0..w {
                let (mut pivot, added) = (panel[sp + j], side.row_mut(sp + c0 + j));
                let mut need = zero(pivot[j] as u8);
                for t in 0..sp {
                    let take = need & !zero(panel[t][j] as u8);
                    (added[t], need) = (take & 1, need & !take);
                    pivot.iter_mut().zip(&panel[t]).for_each(|(x, y)| *x += y & take as u16);
                }
                failed |= need;
                let inverse = f.inverse(core::mem::replace(&mut pivot[j], 1) as u8) as u16;
                pivot = pivot.map(|x| f.reduce16(x * inverse));
                // One more at j clears that entry in the same pass: x_j + (p - x_j)(1 + inverse) = -x_j inverse.
                let mut y = pivot;
                y[j] += 1;
                sys::eliminate(f.p, &mut panel, j, &y);
                panel[sp + j] = pivot;
            }
            b.set(Rows(g, spare, 0), m);
            b.product(f.p, false, Rows(side, block, 0), Base::Same, g, block);
            for i in 0..m {
                let (x, y) = (&mut g.row_mut(i)[c0..c0 + w], side.row_mut(i));
                y[..w].copy_from_slice(x);
                x.fill(0);
                if let Some(j) = i.checked_sub(sp + c0).filter(|j| *j < w) {
                    x[j] = 1;
                    y.copy_from_slice(&panel[sp + j].map(|x| x as u8));
                }
            }
            sys::wipe(panel.as_flattened_mut());
            let others = [&all[..sp + c0], &all[sp + c0 + w..]].concat();
            b.set(Rows(g, block, 0), m);
            b.product(f.p, false, Rows(side, block, 0), Base::Zero, g, block);
            b.set(Rows(g, block, 0), m);
            b.product(f.p, true, Rows(side, &others, 0), Base::Same, g, &others);
        }
        (failed == 0).then_some(()).ok_or(Error::Window)
    }

    /// Frame(e, draw) in n coordinates, and the sums b + io b' of the pairs from number 'single' on; the result is in a[3].
    /// 'draw' fills a matrix with one row for each coordinate. Branches and look-ups read inner products only, which do not tell the frame.
    pub(crate) fn frame(
        &mut self,
        f: Field,
        n: usize,
        e: usize,
        single: usize,
        mut draw: impl FnMut(&mut Mat, &mut Packed) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let (m, all, Work { b, a: [v, vt, x, out, ..], .. }) = (e + 16, range(0, n.max(e + 16)), self);
        let root: Vec<u8> = (0..f.p).map(|a| (1..f.p).find(|g| f.mul(f.mul(*g, *g), a) == f.p - 1).unwrap_or(0)).collect();
        v.shape(n, m);
        vt.shape(m, n);
        x.shape(m, 2 * m);
        let before = b.work;
        'again: for _ in 0..16 {
            b.work = before;
            draw(v, b)?;
            transpose(v, &all[..n], vt, &all[..m]);
            // Row l: the products of v_l with the vectors as drawn, then v_l as a combination of them.
            for l in 0..m {
                x.row_mut(l).fill(0);
                x.row_mut(l)[m + l] = 1;
            }
            b.set(Rows(v, &all[..n], 0), m);
            b.product(f.p, false, Rows(vt, &all[..m], 0), Base::Zero, x, &all[..m]);
            let (mut free, mut taken, mut end): (Vec<usize>, _, _) = ((0..m).collect(), vec![], 0);
            for _ in 0..e {
                let Some(i) = free.iter().position(|j| root[x.row(*j)[*j] as usize] != 0) else { continue 'again };
                let j = free.remove(i);
                let (g, start) = (root[x.row(j)[j] as usize], free[0] / 64 * 64);
                end = end.max((m + j + 64) / 64 * 64);
                f.scale(&mut x.row_mut(j)[start..end], g);
                let row = x.row(j)[..end].to_vec();
                free.iter().for_each(|l| f.add_multiple(&mut x.row_mut(*l)[start..end], row[*l], &row[start..]));
                taken.push(j as u32);
            }
            for pair in taken[single..].chunks(2) {
                let row = x.row(pair[1] as usize).to_vec();
                f.add_multiple(x.row_mut(pair[0] as usize), f.io, &row);
            }
            let kept: Vec<u32> = taken[..single].iter().chain(taken[single..].iter().step_by(2)).copied().collect();
            out.shape(kept.len(), n + 1);
            b.set(Rows(vt, &all[..m], 0), n);
            b.product(f.p, false, Rows(x, &kept, m), Base::Zero, out, &all[..kept.len()]);
            return Ok(());
        }
        Err(Error::Sampler)
    }
}
