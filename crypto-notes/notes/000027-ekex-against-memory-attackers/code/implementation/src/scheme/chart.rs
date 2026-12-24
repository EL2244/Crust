//! Charts (section 3 of the SPEC.md of eKEX): from a header and a body to all coordinates, and back.
//! Only read_header has an address or branch that depends on a code or its pivots.
use super::{code::*, field::*, params::*};
use crate::sys::{self, transpose, Base, Mat, Rows, NONE};
use crate::Error;

const W: usize = WINDOW;
/// Columns cleared at a time.
const PANEL: usize = 256;

/// The chart of a self-orthogonal code of length n and dimension d.
#[derive(Clone, Copy)]
pub(crate) struct Chart {
    pub n: usize,
    pub d: usize,
    pub high: bool,
    pub g: usize,
    pub r: usize,
    pub free: usize,
    /// Symbols of the body and of a functional.
    pub body: usize,
    pub values: usize,
}
impl Chart {
    pub(crate) fn new((n, k): (usize, usize), high: bool) -> Chart {
        let d = if high { n - k } else { k };
        let (g, r) = (d - W, n + 2 * W - 2 * d);
        Chart { n, d, high, g, r, free: r - W, body: g * (r - W) + g * (g - 1) / 2, values: k }
    }
    /// A *note* holds all of a message but the body: 48 masks for the pivots, the run's number, and from here on header row a.
    /// The functional is at a = w, and shifts or a second functional are at a = w+1.
    pub(crate) fn at(&self, a: usize) -> usize {
        64 + a.min(W) * self.free.next_multiple_of(64) + (a > W) as usize * self.values.next_multiple_of(64)
    }
    pub(crate) fn head<'a>(&self, note: &'a [u8], a: usize) -> &'a [u8] {
        &note[self.at(a)..][..if a < W { self.free } else { self.values }]
    }
    pub(crate) fn rows<'a>(self, body: &'a [u8]) -> impl DoubleEndedIterator<Item = (usize, &'a [u8])> {
        (0..self.g).map(move |i| (i, &body[i * self.free + (i * i - i) / 2..][..self.free + i]))
    }
    pub(crate) fn write_header(&self, par: &Params, note: &[u8], out: &mut Vec<u8>) {
        out.extend(note[..2 * W].chunks(8).map(|c| c.iter().zip(0..).fold(0, |s, (x, j)| s | x & 1 << j)));
        (0..W).for_each(|a| put_row(par, self.head(note, a), out));
    }
    pub(crate) fn read_header<'a>(&self, par: &Params, bytes: &'a [u8], note: &mut [u8]) -> Result<&'a [u8], Error> {
        let (pivots, mut bytes) = bytes.split_at(6);
        (0..2 * W).for_each(|j| note[j] = (pivots[j / 8] >> (j % 8) & 1).wrapping_neg());
        let pivots: Vec<usize> = (0..2 * W).filter(|j| note[*j] != 0).collect();
        for a in 0..W {
            bytes = get_row(par, bytes, &mut note[self.at(a)..], self.free)?;
        }
        let good = pivots.len() == W && (0..W).all(|a| self.head(note, a)[..pivots[a] - a].iter().all(|x| *x == 0));
        good.then_some(bytes).ok_or(Error::Malformed)
    }
    /// The rows of y: the header, room for m new vectors, the body, and S (zero in the low form); free entries and then those of Q.
    pub(crate) fn load(&self, m: usize, note: &[u8], body: &[u8], y: &mut Mat) {
        y.shape(self.d + m + 1, self.n - self.d);
        let last = if self.high { self.head(note, W) } else { &[] };
        let rows = (0..W).map(|a| self.head(note, a)).chain((0..m).map(|_| &[][..])).chain(self.rows(body).map(|r| r.1)).chain([last]);
        for (i, x) in rows.enumerate() {
            let (a, b) = y.row_mut(i).split_at_mut(x.len());
            a.copy_from_slice(x);
            b.fill(0);
        }
    }
}
/// Sorts the first 2w coordinates, each with a byte: pivots, then free ones.
pub(crate) fn by_pivots(pivots: &[u8], x: &mut [u8], swaps: &mut Vec<[u32; 3]>) {
    let mut keys: [u32; 2 * W] = core::array::from_fn(|j| (!pivots[j] as u32) << 16 | (j as u32) << 8 | x[j] as u32);
    swaps.clear();
    sort(&mut keys, 0, 2 * W, 0, swaps);
    x.iter_mut().zip(keys).for_each(|(x, k)| *x = k as u8);
    sys::wipe(&mut keys);
}

impl Work {
    /// Column i of a[5] becomes row i of y, completed: rows 0..R are the pivots and the free coordinates, and row R+2j is Q_j.
    /// With pivots given, row j < N is coordinate j. There is room for 'more' rows.
    pub(crate) fn spread(&mut self, f: Field, s: Chart, m: usize, y: &Mat, more: usize, pivots: Option<&[u8]>) {
        let (Chart { n, g, r, free, .. }, h, Work { b, a: [gram, side, .., t, _], swaps }) = (s, f.p / 2 + 1, self);
        let (e, all) = (W + m, range(0, n + m + 1));
        t.shape(n + more, e + g + 1);
        transpose(y, &all[..e + g + 1], t, &all[W..r].iter().chain(all[r..n].iter().step_by(2)).copied().collect::<Vec<_>>());
        for a in 0..W {
            t.row_mut(a).fill(0);
            t.row_mut(a)[a] = 1;
        }
        b.set(Rows(t, &all[W..r], 0), e + g);
        gram.shape(192, e + g);
        for from in (0..g).step_by(192).rev() {
            let l = 192.min(g - from);
            b.narrow(e + from + l);
            b.product(f.p, true, Rows(y, &all[e + from..][..l], 0), Base::Zero, gram, &all[..l]);
            for j in from..from + l {
                let (q, other) = t.pair(r + 2 * j, r + 2 * j + 1);
                q[..e + j].copy_from_slice(&gram.row(j - from)[..e + j]);
                f.add_multiple(&mut q[e..e + j], f.p - 1, &y.row(e + j)[free..]);
                let x = f.mul(h, gram.row(j - from)[e + j]);
                q[e + j] = x;
                if pivots.is_some() {
                    other.fill(0);
                    f.add_multiple(other, f.io, q);
                    (q[e + j], other[e + j]) = (f.add(x, h), f.mul(f.io, f.add(x, h - 1)));
                }
            }
        }
        if let Some(pivots) = pivots {
            by_pivots(pivots, &mut [0; 2 * W], swaps);
            swaps.reverse();
            sys::route(t, &all[..2 * W], e + g + 1, swaps, side);
        }
    }
    /// Signs and moves the given rows of a[5].
    pub(crate) fn shuffle(&mut self, f: Field, places: &[u32], columns: usize, (mut target, mut signs): (Vec<u32>, Vec<u8>)) {
        let Work { a: [_, side, .., t, _], swaps, .. } = self;
        for (i, s) in places.iter().zip(&signs) {
            t.row_mut(*i as usize).iter_mut().for_each(|x| *x = f.neg_if(*s, *x));
        }
        swaps.clear();
        sort(&mut target, 0, places.len(), 0, swaps);
        sys::route(t, places, columns, swaps, side);
        sys::wipe(&mut signs);
    }
    /// The header from the rows 'pool' of a[6], whose columns are: nf functionals, w zeros, the coordinates from 2w on, others up to
    /// 'width', and the first 2w coordinates. The zeros are room for the free ones among these. Row top+j becomes the header row with
    /// pivot j, or else minus the unit vector in that room. The note gets the header, and the first w rows of the pool its rows.
    pub(crate) fn header(&mut self, f: Field, s: Chart, pool: &[u32], [nf, width, top]: [usize; 3], note: &mut [u8]) -> Result<(), Error> {
        assert!(2 * W + pool.len() <= 128);
        let Work { b, a: [found, pick, .., a], .. } = self;
        let entry = |i: usize, j: usize| if j < 2 * W { a.row(pool[i] as usize)[width + j] } else { (j == 2 * W + i) as u8 };
        let mut rows: Vec<[u8; 128]> = (0..pool.len()).map(|i| core::array::from_fn(|j| entry(i, j))).collect();
        let (all, mut count) = (range(0, 2 * W), 0);
        found.shape(2 * W, 128);
        pick.shape(W, 2 * W);
        for j in 0..2 * W {
            let mut row = [0; 128];
            for y in &rows[..pool.len()] {
                let take = zero(row[j]) & !zero(y[j]);
                row.iter_mut().zip(y).for_each(|(x, y)| *x |= y & take);
            }
            let inverse = f.inverse(row[j]);
            f.scale(&mut row, inverse);
            rows.iter_mut().map(|y| (f.neg(y[j]), y)).for_each(|(c, y)| f.add_multiple(y, c, &row));
            note[j] = mask(row[j]);
            rows.push(row);
            a.row_mut(top + j)[..width].fill(0);
            for i in 0..W {
                pick.row_mut(i)[j] = zero(count ^ i as u8) & note[j] & 1;
                a.row_mut(top + j)[nf + i] = zero(j as u8 - count ^ i as u8) & !note[j] & 1;
            }
            count += note[j] & 1;
        }
        for j in 0..2 * W {
            found.row_mut(j)[..128].copy_from_slice(&rows[pool.len() + j]);
            found.row_mut(j)[j] |= (f.p - 1) & !note[j];
        }
        sys::wipe(rows.as_flattened_mut());
        let top = range(top, top + 2 * W);
        b.set(Rows(a, &[&top, pool].concat(), 0), width);
        b.product(f.p, false, Rows(found, &all, 0), Base::Zero, a, &top);
        b.set(Rows(a, &top, 0), nf + s.free);
        b.product(f.p, false, Rows(pick, &all[..W], 0), Base::Zero, a, &pool[..W]);
        (0..W).for_each(|i| note[s.at(i)..][..s.free].copy_from_slice(&a.row(pool[i] as usize)[nf..][..s.free]));
        (count as usize == W).then_some(()).ok_or(Error::Window)
    }
    /// The chart s of the words that vanish on the rows 'cut' of a[5]. Coordinate j is row at[j], and the first 'fixed' ones were not
    /// masked; the rows 'values' are functionals. Returns the rows of a[6] with the basis and S: functionals, free entries, Q.
    /// Columns that meet a coordinate that was not masked are cleared last; a zero pivot is mended by one of the sums of all rows
    /// with the coefficients in 'coins'.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn chart(
        &mut self,
        f: Field,
        s: Chart,
        coins: (&Mat, usize),
        [at, values, cut]: [&[u32]; 3],
        fixed: usize,
        note: &mut [u8],
        body: &mut [u8],
    ) -> Result<Vec<u32>, Error> {
        let (Chart { g, r, free, .. }, sp, Work { b, a: [small, side, left, _, _, t, a], .. }) = (s, coins.1, &mut *self);
        let (n, nf, late) = (g + cut.len(), values.len(), fixed.saturating_sub(r).div_ceil(2).min(g));
        let (d, width) = (n + W, nf + free + g);
        let mut row = vec![0; d + 1];
        for pair in at[r..].chunks(2) {
            let (x, y) = t.pair(pair[0] as usize, pair[1] as usize);
            row.copy_from_slice(&x[..d + 1]);
            f.add_multiple(x, f.io, y);
            y[..d + 1].copy_from_slice(&row);
            f.add_multiple(y, f.p / 2, x);
        }
        sys::wipe(&mut row);
        let [p, q] = [r, r + 1].map(|from| at[from..].iter().step_by(2).copied().collect::<Vec<_>>());
        // The columns to clear stand last, panel by panel from the right, so that what is left to do is always in front.
        let turned = |x: &[u32]| x.chunks(PANEL).rev().flatten().copied().collect::<Vec<_>>();
        let columns = [values, &[NONE; W], &at[2 * W..r], &q, &at[..2 * W], &turned(&[&p[late..], &p[..late], cut].concat())].concat();
        let (end, all) = (d + 1 + sp, range(0, d + 1 + sp + PANEL));
        let spare = &all[d + 1..end];
        a.shape(end + 2 * W, columns.len());
        transpose(t, &columns, a, &all[..d + 1]);
        b.set(Rows(a, &all[..d], 0), columns.len());
        b.product(f.p, false, Rows(coins.0, &all[..sp], 0), Base::Zero, a, spare);
        left.shape(end, PANEL);
        for from in (0..n).step_by(PANEL) {
            let w = PANEL.min(n - from);
            let (block, rest, front) = (&all[from..from + w], &all[from + w..end], columns.len() - from - w);
            small.shape(sp + w, sp + w);
            for (i, x) in spare.iter().chain(block).enumerate() {
                let (row, more) = small.row_mut(i).split_at_mut(w);
                row.copy_from_slice(&a.row(*x as usize)[front..][..w]);
                more.fill(0);
                if i < sp {
                    more[i] = 1;
                }
            }
            Self::invert(f, b, small, side, sp, w)?;
            b.set(Rows(a, &[block, spare].concat(), 0), front);
            b.product(f.p, false, Rows(small, &all[sp..sp + w], 0), Base::Zero, a, block);
            (from + w..end).for_each(|i| left.row_mut(i)[..w].copy_from_slice(&a.row(i)[front..][..w]));
            b.set(Rows(a, block, 0), front);
            b.product(f.p, true, Rows(left, rest, 0), Base::Same, a, rest);
        }
        self.header(f, s, &[&all[n..d], spare].concat(), [nf, width, end], note)?;
        // Back: a row needs the Q_j before its own only.
        let (Work { b, a: [_, _, left, .., a], .. }, later) = (self, [range(end, end + 2 * W), turned(&all[..n])].concat());
        left.shape(PANEL, later.len());
        for (from, to) in [(d, d + 1)].into_iter().chain((0..n).step_by(PANEL).rev().map(|i| (i, n.min(i + PANEL)))) {
            let inner = 2 * W + n.saturating_sub(to);
            (from..to).for_each(|i| left.row_mut(i - from)[..inner].copy_from_slice(&a.row(i)[width..][..inner]));
            b.set(Rows(a, &later[..inner], 0), width.min(nf + free + late + to));
            for part in (from..to).step_by(PANEL / 2).rev() {
                let l = (to - part).min(PANEL / 2);
                b.narrow(nf + free + late + part + l);
                b.product(f.p, true, Rows(left, &all[part - from..][..l], 0), Base::Same, a, &all[part..part + l]);
            }
        }
        let (basis, mut to) = ([&all[g - late..g], &all[..g - late], &all[n..d + 1]].concat(), 0);
        for i in 0..g {
            body[to..to + free + i].copy_from_slice(&a.row(basis[i] as usize)[nf..][..free + i]);
            to += free + i;
        }
        Ok(basis)
    }
}
