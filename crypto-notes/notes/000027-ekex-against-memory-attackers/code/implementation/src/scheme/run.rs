//! The values of one run, and the samples.
use super::{code::*, coins::Stream, decode::Decoder, field::*, pack::Group, params::*};
use crate::sys::{self, Base, Mat, Rows};
use crate::Error;

pub(crate) const BLOCK: usize = 64;

/// What a party keeps about one run.
#[derive(Clone, Default)]
pub(crate) struct Run {
    pub number: u32,
    /// Alice: her bit. Bob: his output, after the dialogues.
    pub bit: u8,
    /// Bob: for each form, b_i plus its offset.
    pub parity: Vec<u8>,
    /// x[t][i] is uniform. For Alice it is the entry or the translation of marked coordinate i in round t, for Bob his translation.
    /// Row M has her translation in step (b) and his o^0, o^1. Row M+1 has the marked entries of her vector z_a.
    pub x: Vec<Vec<u8>>,
    /// Alice: her last opening, the factors with which she reads Bob's answer, and the vector that she decoded.
    pub(super) z: Vec<u8>,
    pub(super) z_others: Vec<u8>,
    pub decoded: Vec<u8>,
}
impl Drop for Run {
    fn drop(&mut self) {
        self.x.iter_mut().chain([&mut self.z, &mut self.z_others, &mut self.parity, &mut self.decoded]).for_each(|x| sys::wipe(x));
        sys::wipe(core::slice::from_mut(&mut self.bit));
    }
}
impl Run {
    /// 255 if t = bit mod 2.
    pub(super) fn own(&self, t: usize) -> u8 {
        mask((t as u8 ^ self.bit ^ 1) & 1)
    }
    pub(super) fn at(&self, t: usize) -> Vec<u8> {
        self.x[t].clone()
    }
    /// Bob's negations on the marked coordinates i, i+1 in round t: the forms a+b and a-b keep their sign if t = parity mod 2.
    pub(super) fn negate(&self, f: Field, t: usize, i: usize, a: &mut [u8], b: &mut [u8]) {
        let (minus, swap) = (mask((t as u8 ^ self.parity[i]) & 1), mask(self.parity[i] ^ self.parity[i + 1]));
        a.iter_mut().zip(b).for_each(|(x, y)| (*x, *y) = (f.neg_if(minus, choose(swap, *y, *x)), f.neg_if(minus, choose(swap, *x, *y))));
    }
}

pub(crate) struct Party<'a> {
    pub par: &'a Params,
    pub seed: Vec<u8>,
    pub work: Work,
    pub(super) group: Group,
    pub(super) got: Received,
    /// To make samples: the transposed basis, and the stream.
    pub(super) basis: Mat,
    pub(super) noise: Option<Stream>,
    pub decoder: Decoder,
    /// A second worker with room for one run.
    pub(super) helper: Option<Box<Party<'a>>>,
}
impl Drop for Party<'_> {
    fn drop(&mut self) {
        sys::wipe(&mut self.seed);
    }
}
impl<'a> Party<'a> {
    pub(crate) fn new(par: &'a Params, seed: Vec<u8>) -> Self {
        let (work, group, got, basis, decoder) = Default::default();
        Party { par, seed, work, group, got, basis, noise: None, decoder, helper: None }
    }
    pub(crate) fn setup(&self, number: u32) -> Result<Run, Error> {
        let (mut coins, mut run) = (Stream::new(&self.seed, 1, 0, number), Run::default());
        (run.number, run.parity) = (number, coins.signs(MARKED).iter().map(|x| x & 1).collect());
        run.x = vec![vec![0; MARKED]; self.par.shape.len() + 2];
        run.x.iter_mut().try_for_each(|x| coins.symbols(self.par.f, x))?;
        Ok(run)
    }
    /// z becomes the given marked part and then the signs of round t.
    pub(super) fn opening(&self, run: &mut Run, t: usize, marked: Vec<u8>) {
        let signs = Stream::new(&self.seed, 3, t, run.number).signs(self.par.shape[t % self.par.shape.len()].0 - MARKED);
        run.z.clear();
        run.z.extend(marked.iter().copied().chain(signs.iter().map(|s| self.par.f.neg_if(*s, 1))));
    }
    /// Alice's translations, from the new vectors at the start of a reply.
    pub(super) fn shifts<'b>(&self, run: &Run, t: usize, mut bytes: &'b [u8]) -> Result<(Vec<u8>, &'b [u8]), Error> {
        let (f, k, Step { s, u, s1, m, .. }) = (self.par.f, MARKED, self.par.step[t]);
        let mut shift = run.at(t.checked_sub(1).unwrap_or(self.par.shape.len()));
        let mut row = vec![0; run.z_others.len() + 64];
        for i in 0..m {
            bytes = get_row(self.par, bytes, &mut row, run.z_others.len())?;
            shift.push(f.add((i < u) as u8, f.dot(&row[..run.z_others.len()], &run.z_others)));
        }
        shift.extend((k..k + s1).map(|j| f.neg(run.z[j])));
        shift.extend((k + s1..k + s).step_by(2).map(|j| f.neg(f.add(run.z[j], f.mul(f.io, run.z[j + 1])))));
        Ok((shift, bytes))
    }
    /// A block of samples. Row i of e is coordinate i of all samples; no address depends on the noise.
    pub(crate) fn samples(&mut self, run: &Run, out: &mut Vec<u8>) -> Result<(), Error> {
        let (par, f, k, n, l, rows) = (self.par, self.par.f, MARKED, self.par.last_chart().n, BLOCK, self.got.others.len());
        let (coins, Work { b, a: [e, sent, ..], .. }) = (self.noise.as_mut().unwrap(), &mut self.work);
        e.shape(n + 2, BLOCK);
        (k..k + HALF).chain([n, n + 1]).for_each(|i| e.row_mut(i).fill(0));
        let mut mu = [[0; BLOCK]; 4];
        coins.symbols(f, mu.as_flattened_mut())?;
        mu.iter().for_each(|x| put_row(self.par, x, out));
        for i in 0..k {
            e.row_mut(i).copy_from_slice(&mu[i % HALF]);
            f.scale(e.row_mut(i), 2);
            let (x, y) = e.pair(n + i / HALF, i);
            f.add_multiple(x, run.x[par.shape.len()][i], y);
        }
        for i in (0..k).step_by(2) {
            let (x, y) = e.pair(i, i + 1);
            run.negate(f, i / HALF, i, x, y);
        }
        let ([mut any, mut twos], mut x) =
            ([self.par.weight[0] + self.par.weight[1], self.par.weight[1]].map(|w| [w as u16; BLOCK]), [0; BLOCK]);
        for i in k + HALF..n {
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
        for i in (par.last_chart().r..n).step_by(2) {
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
        Ok(())
    }
    /// Reads one block: <e,w>/2 + <mu,y> for each sample, where w is the sign vector of z_a.
    pub(crate) fn read_samples(&mut self, run: &Run, mut bytes: &[u8]) -> Result<(), Error> {
        let (f, mut row, mut sum, mut mu) = (self.par.f, [0; BLOCK], [0u32; BLOCK], [[0; BLOCK]; 4]);
        for x in &mut mu {
            bytes = get_row(self.par, bytes, x, BLOCK)?;
        }
        for z in &run.z_others {
            bytes = get_row(self.par, bytes, &mut row, BLOCK)?;
            sum.iter_mut().zip(row).for_each(|(s, x)| *s += (x as u16 * *z as u16) as u32);
        }
        Ok(self.decoder.seen.extend((0..BLOCK).map(|j| [mu[0][j], mu[1][j], mu[2][j], mu[3][j], f.mul(f.p / 2 + 1, f.reduce(sum[j]))])))
    }
}
