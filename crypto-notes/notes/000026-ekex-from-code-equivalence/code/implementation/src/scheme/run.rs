//! One run (SPEC sections 4 and 5). Both values of a party's bit execute the same operations on the same sizes.
use super::{code::*, coins::Stream, field::*, pack::HalfBatch, params::*};
use crate::sys::{self, Base, Mat, Rows};
use crate::Error;

pub(crate) const BLOCK: usize = 64;

/// What a party keeps about one run.
pub(crate) struct Run {
    pub number: u32,
    pub bit: u8,
    x: [Vec<u8>; 4],
    /// Alice: her last opening, and the factors with which she reads Bob's new vectors.
    /// Bob: the opening z' that he draws, and the factors of the rows of a block in rho.
    pub(super) z: Vec<u8>,
    pub(super) z_others: Vec<u8>,
}
impl Drop for Run {
    fn drop(&mut self) {
        self.x.iter_mut().chain([&mut self.z, &mut self.z_others]).for_each(|x| sys::wipe(x));
        sys::wipe(core::slice::from_mut(&mut self.bit));
    }
}
impl Run {
    /// 255 if t = bit mod 2.
    pub(super) fn own(&self, t: usize) -> u8 {
        mask((t as u8 ^ self.bit ^ 1) & 1)
    }
    /// 255 if Bob negates coordinates 0 to 3 of his reply to round t >= 1.
    pub(super) fn negates(&self, t: usize) -> u8 {
        !self.own(t)
    }
    /// The exchanges that put (x_0, x_1, co_0, co_1, x_2, x_3) in Bob's order.
    pub(super) fn order(&self) -> [[u32; 3]; 4] {
        [0, 1, 2, 3].map(|i| [i, i + 2, self.own(1) as i8 as u32])
    }
    /// x[0][j], x[1][j], -h x[2][j], -h x[3][j]: Alice's (j = 0) and Bob's (j = 1) candidates for the values of the two cosets.
    fn pairs(&self, f: Field, j: usize) -> [u8; 4] {
        [0, 1, 2, 3].map(|i| f.mul([1, f.p / 2][i / 2], self.x[i][j]))
    }
    /// What is added to the marked part of coset b, and the marked part of z'.
    pub(super) fn names(&self, f: Field, spare: [u8; 4]) -> [[u8; 6]; 2] {
        let (one, y) = (self.own(1), self.pairs(f, 1));
        let [a, b, c, d] = [0, 1, 2, 3].map(|i| choose(one, spare[i ^ 2], spare[i]));
        [[0, 0, f.neg(self.x[2][2]) & one, f.neg(self.x[3][2]) & one, a, b], [y[0] & one, y[1] & one, y[2] & !one, y[3] & !one, c, d]]
    }
}

pub(crate) struct Party<'a> {
    pub par: &'a Params,
    pub seed: Vec<u8>,
    pub work: Work,
    /// Multiply-adds that stand for the work on bodies outside products.
    pub moved: u64,
    pub(super) group: HalfBatch,
    pub(super) got: Received,
    /// To make samples: the transposed basis, and the stream. To read them: the sum of far(rho).
    pub(super) basis: Mat,
    pub(super) noise: Option<Stream>,
    score: u32,
}
impl Drop for Party<'_> {
    fn drop(&mut self) {
        sys::wipe(&mut self.seed);
        sys::wipe(core::slice::from_mut(&mut self.score));
    }
}
impl<'a> Party<'a> {
    pub(crate) fn new(par: &'a Params, seed: Vec<u8>) -> Self {
        Party {
            par,
            seed,
            work: Work::default(),
            moved: 0,
            group: HalfBatch::default(),
            got: Received::default(),
            basis: Mat::default(),
            noise: None,
            score: 0,
        }
    }
    pub(crate) fn setup(&self, number: u32, bob: bool) -> Result<Run, Error> {
        let mut coins = Stream::new(&self.seed, 1, 0, number);
        let mut run = Run { number, bit: coins.take(1)[0] & 1, x: Default::default(), z: vec![], z_others: vec![] };
        for x in &mut run.x {
            x.resize(self.par.shape.len() + 2, 0);
            coins.symbols(self.par.f, x)?;
            x[0] *= !bob as u8;
        }
        Ok(run)
    }
    fn series(&self, x: &[u8], t: usize) -> u8 {
        self.par.f.reduce((1..=t).step_by(2).map(|i| self.par.lambda[i] as u32 * x[t - i] as u32).sum())
    }
    pub(super) fn offset(&self, run: &Run, t: usize) -> [u8; 4] {
        let f = self.par.f;
        core::array::from_fn(|i| {
            choose(run.own(t), run.x[i][t + i / 2], f.add(f.mul(2, run.x[i][t + i / 2 + 1]), self.series(&run.x[i], t + i / 2)))
        })
    }
    pub(super) fn word(&self, run: &mut Run, t: usize) {
        self.signed(run, t, &[0, 1, 2, 3].map(|i| run.x[i][t + i / 2]))
    }
    /// z becomes the given marked part and then the signs of round t.
    pub(super) fn signed(&self, run: &mut Run, t: usize, names: &[u8]) {
        let signs = Stream::new(&self.seed, 3, t, run.number).signs(self.par.shape[t].0 - 4);
        run.z.clear();
        run.z.extend(names.iter().copied().chain(signs.iter().map(|s| self.par.f.neg_if(*s, 1))));
    }
    /// Alice's translations, from the new vectors at the start of a reply.
    pub(super) fn shifts<'b>(&self, run: &Run, t: usize, mut bytes: &'b [u8]) -> Result<(Vec<u8>, &'b [u8]), Error> {
        let (f, Step { s, u, s1, m, .. }) = (self.par.f, self.par.step[t]);
        let mut shift: Vec<u8> = (0..4).map(|i| f.neg(f.add(run.z[i], self.series(&run.x[i], t - 1 + i / 2)))).collect();
        let mut row = vec![0; run.z_others.len() + 64];
        for i in 0..m {
            bytes = get_row(self.par, bytes, &mut row, run.z_others.len())?;
            shift.push(f.add((i < u) as u8, f.dot(&row[..run.z_others.len()], &run.z_others)));
        }
        shift.extend((4..4 + s1).map(|j| f.neg(run.z[j])));
        shift.extend((4 + s1..4 + s).step_by(2).map(|j| f.neg(f.add(run.z[j], f.mul(f.io, run.z[j + 1])))));
        Ok((shift, bytes))
    }
    /// A block of l samples. Row i of e is coordinate i of all samples; no address depends on the noise.
    pub(crate) fn samples(&mut self, run: &Run, l: usize, out: &mut Vec<u8>) -> Result<(), Error> {
        let (f, rows) = (self.par.f, self.got.others.len());
        let (n, offset) = (self.par.shape[0].0 + 2, run.pairs(f, 0).map(|x| f.neg(x)));
        let (coins, Work { b, a: [e, sent, ..], .. }) = (self.noise.as_mut().unwrap(), &mut self.work);
        e.shape(n + 2, BLOCK);
        [4, 5, n, n + 1].into_iter().for_each(|i| e.row_mut(i).fill(0));
        let mut mu = [[0; BLOCK]; 4];
        (0..2).try_for_each(|i| coins.symbols(f, &mut mu[i][..l]))?;
        for i in (0..4).rev() {
            let own = run.own(i / 2);
            mu[i] = mu[i % 2].map(|x| x & own);
            f.add_multiple(e.row_mut(n + i / 2), offset[i], &mu[i]);
            e.row_mut(i).copy_from_slice(&mu[i]);
        }
        let ([mut any, mut twos], mut x) =
            ([self.par.weight[0] + self.par.weight[1], self.par.weight[1]].map(|w| [w as u16; BLOCK]), [0; BLOCK]);
        for i in 6..n {
            let d = 2 * (n - i) as u16;
            let limit = (65536 % d as u32) as u16;
            x.iter_mut().zip(coins.take(2 * l).as_chunks().0).for_each(|(x, y)| *x = u16::from_le_bytes(*y));
            let mut again = sys::low_products(&x, d, limit) & !0 >> (BLOCK - l);
            while again != 0 {
                let j = again.trailing_zeros() as usize;
                x[j] = (0..64).map(|_| coins.word()).find(|y| y.wrapping_mul(d) >= limit).ok_or(Error::Sampler)?;
                again &= again - 1;
            }
            sys::high_products(&mut x, d);
            let row: &mut [u8; BLOCK] = e.row_mut(i).try_into().unwrap();
            for j in 0..BLOCK {
                let v = x[j];
                let (one, two) = ((v / 2).wrapping_sub(any[j]) >> 15, (v / 2).wrapping_sub(twos[j]) >> 15);
                (any[j], twos[j]) = (any[j] - one, twos[j] - two);
                row[j] = (one + two + (v & one) * (f.p as u16 - 2 - 2 * two)) as u8;
            }
        }
        let all = range(0, rows);
        for i in (self.par.last_chart().r..n).step_by(2) {
            let (x, y) = e.pair(i, i + 1);
            let old: [u8; BLOCK] = *x.first_chunk().unwrap();
            f.add_multiple(x, f.io, y);
            y.copy_from_slice(&old);
            f.add_multiple(y, f.p / 2, x);
        }
        sent.shape(rows, BLOCK);
        b.set(Rows(e, &self.got.pivots, 0), l);
        b.product(f.p, false, Rows(&self.basis, &all, 0), Base::Other(e, &self.got.others), sent, &all);
        (0..rows).for_each(|i| put_row(self.par, &sent.row(i)[..l], out));
        Ok(sys::wipe(mu.as_flattened_mut()))
    }
    /// Bob reads one block.
    pub(crate) fn read_samples(&mut self, run: &Run, l: usize, mut bytes: &[u8]) -> Result<(), Error> {
        let (f, mut row, mut sum) = (self.par.f, [0; BLOCK], [0u32; BLOCK]);
        for z in &run.z_others {
            bytes = get_row(self.par, bytes, &mut row, l)?;
            sum.iter_mut().zip(row).for_each(|(s, x)| *s += (x as u16 * *z as u16) as u32);
        }
        let half = sum.map(|x| f.mul(f.p / 2, f.reduce(x)));
        Ok(self.score += half.iter().map(|x| f.neg(*x).min(*x) as u32).sum::<u32>())
    }
    /// After the last block: 0 to keep the run and 1 to discard it.
    pub(crate) fn verdict(&mut self) -> u8 {
        (core::mem::take(&mut self.score) > self.par.threshold) as u8
    }
}
#[cfg(test)]
#[path = "../tests/values.rs"]
mod values;
