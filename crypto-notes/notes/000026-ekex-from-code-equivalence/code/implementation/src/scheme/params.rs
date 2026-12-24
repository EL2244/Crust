//! The parameter file (SPEC section 1).
use super::{chart::Chart, field::Field, keccak::xof};
use crate::{sys::Codec, Error};

/// The dimension of a header. Its pivots lie among twice as many coordinates.
pub(crate) const WINDOW: usize = 24;

/// The step from a round to the next lower one, in the letters of the specification.
#[derive(Clone, Copy, Default)]
pub(crate) struct Step {
    pub s: usize,
    pub u: usize,
    pub c: usize,
    pub y: usize,
    pub y1: usize,
    pub s1: usize,
    pub m: usize,
    /// c + q
    pub last: usize,
}

/// The digest pd of params/eKEX-321.txt.
const EKEX: &str = "10d954d4c4e0a78cc6c32305f80d4110fb91ac3b5867e789d55f58a951da5db9";

/// A parameter set.
pub struct Params {
    pub(crate) f: Field,
    /// Length and dimension of round t.
    pub(crate) shape: Vec<(usize, usize)>,
    /// The step from round t; entry 0 is not used.
    pub(crate) step: Vec<Step>,
    pub(crate) weight: [usize; 2],
    pub(crate) samples: usize,
    pub(crate) threshold: u32,
    pub(crate) runs: usize,
    pub(crate) floor: usize,
    pub(crate) cap: usize,
    pub(crate) flips: usize,
    pub(crate) batches: u8,
    /// z0, c1 and kt.
    pub(crate) pack: [usize; 3],
    /// The extra rows of an elimination; not part of the specification.
    pub(crate) spare: usize,
    pub(crate) codec: Codec,
    /// Bits for eight symbols.
    pub(crate) group: usize,
    pub(crate) lambda: Vec<u8>,
    pub(crate) digest: [u8; 32],
    /// Replaces every verdict.
    #[cfg(test)]
    pub(crate) force: Option<u8>,
}
impl Params {
    /// Reads the text of a parameter file.
    pub fn parse(text: &str) -> Result<Params, Error> {
        Self::read(text).ok_or(Error::Parameters)
    }
    /// Whether these are the parameters of the paper.
    pub fn is_ekex(&self) -> bool {
        self.digest.map(|b| format!("{b:02x}")).concat() == EKEX
    }
    fn read(text: &str) -> Option<Params> {
        let lines = |word: &str| -> Option<Vec<Vec<usize>>> {
            let all = text.lines().map(|l| l.split_whitespace().collect::<Vec<_>>()).filter(|l| l.first() == Some(&word));
            all.map(|l| l[1..].iter().map(|x| x.parse::<u32>().ok().map(|x| x as usize)).collect()).collect()
        };
        let need = |ok: bool| ok.then_some(());
        let ([p], mut cells) = (lines("prime")?.concat().try_into().ok()?, lines("cell")?);
        let [n1, n2, samples, threshold] = lines("lock")?.concat().try_into().ok()?;
        let [runs, floor, cap, flips, batches] = lines("batch")?.concat().try_into().ok()?;
        let pack @ [z0, c1, kt] = lines("pack")?.concat().try_into().ok()?;
        need(runs <= 760 && (1..=cap).contains(&floor) && cap <= runs && flips <= 4 && (1..256).contains(&batches))?;
        // Short keys exist for tests only.
        need(floor >= 80 || cfg!(any(test, feature = "testing")))?;
        need([5, 13, 17, 29, 37, 41, 53, 61].contains(&p) && (2..1000).contains(&cells.len()))?;
        need(runs % 4 == 0 && runs / 2 < p * p && z0 + c1 <= runs / 4 && (1..=runs / 2).contains(&kt))?;
        need(cells.iter().all(|c| c.len() == 3 && c[1] + c[2] >= 10 && c[0] + 4 > c[1] + c[2] + 2 * WINDOW))?;
        let rest = vec![n1, n2, samples, threshold, runs, floor, cap, flips, batches, 1, runs, 4, z0, c1, kt];
        let list = [vec![p, cells.len()], cells.concat(), rest].concat();
        let digest = xof::<32>(1, &[&list.iter().flat_map(|x| (*x as u32).to_le_bytes()).collect::<Vec<_>>()]);
        cells.reverse();
        let (mut shape, mut step) = (vec![], vec![Step::default()]);
        for c in &cells {
            let [n, a, b] = c[..].try_into().ok()?;
            let twice = (n + 4 + a).checked_sub(b)?;
            need(n % 2 == 1 && a * b == 0 && twice % 2 == 0 && n <= 16000 && (n + 4) * (p - 1) * (p - 1) < 1 << 24)?;
            need(twice / 2 >= 4 + WINDOW && twice / 2 + WINDOW <= n + 4)?;
            shape.push((n + 4, twice / 2));
        }
        for t in 1..cells.len() {
            let (a, b) = (&cells[t], &cells[t - 1]);
            let (s, u, y, c) = (a[0].saturating_sub(b[0]), b[0].saturating_sub(a[0]), a[2].checked_sub(b[2])?, b[1].checked_sub(a[1])?);
            let (q, y1) = ((y + s).checked_sub(u + c)? / 2, (u + c).min(y));
            need((q == 0 || a[1] == 0) && (c == 0 || b[2] == 0) && 4 + s + WINDOW <= shape[t].1 && 4 + u + WINDOW <= shape[t - 1].1)?;
            step.push(Step { s, u, c, y, y1, s1: u + c - y1, m: (y + y1) / 2, last: c + q });
        }
        need(cells[0][2] == 0 && cells.last()?[1] == 0 && n1 % 2 == 0 && n1 + n2 <= cells[0][0])?;
        need((1..1 << 24).contains(&samples))?;
        let (f, mut lambda) = (Field::new(p as u8), vec![0, p.div_ceil(2) as u8]);
        for i in 2..cells.len() + 2 {
            lambda.push(f.mul(f.p / 2, f.reduce((1..i - 1).map(|j| lambda[j] as u32 * lambda[i - 1 - j] as u32).sum())));
        }
        let (group, threshold, batches) = (p.pow(8).ilog2() as usize + 1, threshold as u32, batches as u8);
        let codec = Codec::new(f.p, group);
        Some(Params {
            f,
            shape,
            step,
            weight: [n1, n2],
            samples,
            threshold,
            runs,
            floor,
            cap,
            flips,
            batches,
            pack,
            spare: 48,
            codec,
            group,
            lambda,
            digest,
            #[cfg(test)]
            force: None,
        })
    }
    /// Bytes of a row of l symbols.
    pub(crate) fn row_bytes(&self, l: usize) -> usize {
        (l.div_ceil(8) * self.group).div_ceil(8)
    }
    pub(crate) fn chart(&self, t: usize) -> Chart {
        Chart::new(self.shape[t], 2 * self.shape[t].1 > self.shape[t].0)
    }
    pub(crate) fn reply_chart(&self, t: usize) -> Chart {
        Chart::new((self.shape[t - 1].0 + self.step[t].c, self.shape[t - 1].1), self.chart(t - 1).high)
    }
    /// The number of bodies that are sent at round t.
    pub(crate) fn pins(&self, t: usize) -> usize {
        if t + 1 == self.shape.len() {
            return self.pack[2];
        }
        self.runs / 4 + self.pack[0] + self.pack[1]
    }
    pub(crate) fn commitment_bytes(&self, t: usize, j: usize) -> usize {
        let s = self.chart(t);
        6 + WINDOW * self.row_bytes(s.free) + self.row_bytes(s.values) + self.row_bytes(s.body) * (j < self.pins(t)) as usize
    }
    pub(crate) fn reply_bytes(&self, t: usize) -> usize {
        let (s, e) = (self.reply_chart(t), self.step[t]);
        let [new, head, body, values] = [self.chart(t).free, s.free, s.body, s.values].map(|l| self.row_bytes(l));
        e.m * new + 6 + WINDOW * head + body + (e.last - e.c + 1) * values
    }
    pub(crate) fn block_bytes(&self, l: usize) -> usize {
        (self.shape[0].0 - self.shape[0].1 + 4) * self.row_bytes(l)
    }
    /// The chart of the code X of the final phase.
    pub(crate) fn last_chart(&self) -> Chart {
        Chart::new((self.shape[0].0 + 2, self.shape[0].1), true)
    }
    pub(crate) fn pair_bytes(&self) -> usize {
        let s = self.last_chart();
        6 + WINDOW * self.row_bytes(s.free) + self.row_bytes(s.body) + 2 * self.row_bytes(s.values)
    }
}
