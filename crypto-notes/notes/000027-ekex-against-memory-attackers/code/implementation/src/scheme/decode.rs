//! Alice decodes four field elements from Bob's samples. This file is not constant time.
use super::{field::*, params::*, run::*};

type Row = [f32; 64];
/// The exact Lee distance is computed for this many candidates.
const CANDIDATES: usize = 64;

#[derive(Default)]
pub(crate) struct Decoder {
    /// For each sample of the run so far: mu, and half the number r.
    pub seen: Vec<[u8; 5]>,
    score: Vec<f32>,
    /// turn[m][0 or 1][j]: cos and sin of -2 pi m j / p, for j < 128; turn[p+m] holds those of -2 pi m / p at every j.
    turn: Vec<[[f32; 128]; 2]>,
}
impl Decoder {
    pub fn new(par: &Params) -> Decoder {
        let p = par.f.p as usize;
        let angle = |m: usize, j: usize| -2. * std::f64::consts::PI * (m * if m < p { j } else { 1 } % p) as f64 / p as f64;
        let turn = (0..2 * p).map(|m| [f64::cos, f64::sin].map(|g| core::array::from_fn(|j| g(angle(m, j)) as f32))).collect();
        Decoder { seen: vec![], score: vec![0.; p.pow(4)], turn }
    }
    /// The score of g is the sum of cos(2 pi (u - <mu,g>)/p) over the samples (mu, u). Its index is g_0 + p g_1 + p^2 g_2 + p^3 g_3.
    fn transform(&mut self, f: Field, mut x: Vec<[u8; 5]>) {
        let p = f.p as usize;
        x.sort_by_key(|x| x[1]);
        // The phase u - mu_0 g_0 - mu_2 g_2 - mu_3 g_3 is -mu_0 (g_0 + at), or -at if mu_0 = 0.
        let [start, by2, by3] =
            [4, 2, 3].map(|i| x.iter().map(|x| f.mul(f.neg_if(mask((i == 4) as u8), x[i]), f.inverse(x[0].max(1)))).collect::<Vec<u8>>());
        let ends: Vec<usize> = (0..=p).map(|b| x.partition_point(|x| (x[1] as usize) < b)).collect();
        let (mut outer, mut sums) = (start, vec![[[0f32; 64]; 2]; p]);
        for g3 in 0..p {
            let mut at = outer.clone();
            for g2 in 0..p {
                for b in 0..p {
                    let [mut c, mut s]: [Row; 2] = [[0.; 64]; 2];
                    for i in ends[b]..ends[b + 1] {
                        let j = at[i] as usize & 63;
                        let [tc, ts] = &self.turn[if x[i][0] == 0 { p + j } else { x[i][0] as usize }];
                        let (tc, ts): (&Row, &Row) = (tc[j..].first_chunk().unwrap(), ts[j..].first_chunk().unwrap());
                        (0..64).for_each(|l| (c[l], s[l]) = (c[l] + tc[l], s[l] + ts[l]));
                    }
                    sums[b] = [c, s];
                }
                for g1 in 0..p {
                    let mut o: Row = [0.; 64];
                    for (b, [c, s]) in sums.iter().enumerate() {
                        let [tc, ts] = [self.turn[b][0][g1], -self.turn[b][1][g1]];
                        (0..64).for_each(|l| o[l] = s[l].mul_add(ts, c[l].mul_add(tc, o[l])));
                    }
                    self.score[((g3 * p + g2) * p + g1) * p..][..p].copy_from_slice(&o[..p]);
                }
                at.iter_mut().zip(&by2).for_each(|(a, b)| *a = f.add(*a, *b));
            }
            outer.iter_mut().zip(&by3).for_each(|(a, b)| *a = f.add(*a, *b));
        }
    }
}
impl Party<'_> {
    /// After the last sample of a run: the vector of least Lee distance among those with the best scores.
    pub(crate) fn decode(&mut self, run: &mut Run) {
        let (f, p, seen) = (self.par.f, self.par.f.p as usize, core::mem::take(&mut self.decoder.seen));
        self.decoder.transform(f, seen.clone());
        // Only scores of about 3.4 standard deviations or more are sorted. A few thousand wrong vectors reach this.
        let cut = 3.4 * (seen.len() as f32 / 2.).sqrt() - 1.;
        let mut best: Vec<(f32, usize)> = self.decoder.score.iter().copied().zip(0..).filter(|x| x.0 > cut).collect();
        best.sort_by(|a, b| b.partial_cmp(a).unwrap());
        let candidates = best.iter().take(CANDIDATES).map(|x| [1, p, p * p, p * p * p].map(|d| (x.1 / d % p) as u8));
        let error = |y: &[u8; 4], x: &[u8; 5]| f.reduce(x[4] as u32 + (0..4).map(|i| f.neg(x[i]) as u32 * y[i] as u32).sum::<u32>());
        let distance = |y: &[u8; 4]| seen.iter().map(|x| error(y, x)).map(|u| u.min(f.p - u) as u32).sum::<u32>();
        run.decoded = candidates.min_by_key(|y| (distance(y), *y)).unwrap_or([0; 4]).to_vec()
    }
}
