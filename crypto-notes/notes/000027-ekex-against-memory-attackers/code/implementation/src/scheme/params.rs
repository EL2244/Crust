//! The parameters. A file has the lines 'prime', 'cell', 'lock', 'batch' and 'pack' of ../checks/README.md; others are ignored.
use super::{chart::Chart, dialogue::Strategy, field::Field, keccak::xof};
use crate::{sys::Codec, Error};

/// The permanently marked coordinates, and those of one of their two blocks.
pub(crate) const MARKED: usize = 8;
pub(crate) const HALF: usize = 4;
/// Alice corrects up to FLIPS bits, and a session tries up to BATCHES batches.
pub(crate) const FLIPS: usize = 4;
pub(crate) const BATCHES: u8 = 8;
const STRATEGY: &str = include_str!("../../../checks/sets/strategy.txt");
/// The dimension of a header. Its pivots lie among twice as many coordinates.
pub(crate) const WINDOW: usize = 24;

/// The step from a round to the next lower one, in the letters of the SPEC.md of eKEX.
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

/// A parameter set.
pub struct Params {
    pub(crate) f: Field,
    /// Length and dimension of round t.
    pub(crate) shape: Vec<(usize, usize)>,
    /// The step from round t; entry 0 is zero and stands for step (a) of the final phase.
    pub(crate) step: Vec<Step>,
    /// The numbers of entries +-1 and +-2 in a noise vector.
    pub(crate) weight: [usize; 2],
    pub(crate) samples: usize,
    /// W, K_0 and K_1.
    pub(crate) runs: usize,
    pub(crate) floor: usize,
    pub(crate) cap: usize,
    /// Delta_w, c-bar and D_f.
    pub(crate) pack: [usize; 3],
    /// The extra rows of an elimination.
    pub(crate) spare: usize,
    pub(crate) strategy: Strategy,
    pub(crate) codec: Codec,
    /// Bits for eight symbols.
    pub(crate) group: usize,
    pub(crate) digest: [u8; 32],
}
impl Params {
    /// Reads the text of a parameter file.
    pub fn parse(text: &str) -> Result<Params, Error> {
        Self::read(text).ok_or(Error::Parameters)
    }
    fn read(text: &str) -> Option<Params> {
        let lines = |word: &str| -> Option<Vec<Vec<usize>>> {
            let all = text.lines().map(|l| l.split_whitespace().collect::<Vec<_>>()).filter(|l| l.first() == Some(&word));
            all.map(|l| l[1..].iter().map(|x| x.parse::<u32>().ok().map(|x| x as usize)).collect()).collect()
        };
        let need = |ok: bool| ok.then_some(());
        let ([p], mut cells) = (lines("prime")?.concat().try_into().ok()?, lines("cell")?);
        let [n1, n2, samples, _] = lines("lock")?.concat().try_into().ok()?;
        let [runs, floor, cap] = lines("batch")?.concat().try_into().ok()?;
        let pack @ [deviation, c_bar, d_f] = lines("pack")?.concat().try_into().ok()?;
        need(p == 53 && (2..1000).contains(&cells.len()) && runs <= 512 && (1..=cap).contains(&floor) && cap <= runs)?;
        need(runs % 2 == 0 && deviation + c_bar <= runs / 2 && (1..=runs).contains(&d_f))?;
        need(cells.iter().all(|c| c.len() == 3 && c[1] + c[2] >= 10 && c[0] + MARKED > c[1] + c[2] + 2 * WINDOW))?;
        let node = |line: &str| line.split(' ').skip(1).map(|x| x.parse::<i32>().unwrap() as u32 as usize).collect();
        let nodes: Vec<Vec<usize>> = STRATEGY.lines().map(node).collect();
        // The parties compare a hash of their parameters and of a fixed identifier of the protocol.
        let (sizes, identifier) = ([n1, n2, samples, 0, runs, floor, cap, FLIPS, BATCHES as usize], [1, 1, 8, 1, 0, 1, 4, 0]);
        let list = [&[p, cells.len()][..], &cells.concat(), &sizes, &identifier, &pack, &nodes.concat()].concat();
        let digest = xof::<32>(1, &[&list.iter().flat_map(|x| (*x as u32).to_le_bytes()).collect::<Vec<_>>()]);
        cells.reverse();
        let (mut shape, mut step) = (vec![], vec![Step::default()]);
        for c in &cells {
            let [n, a, b] = c[..].try_into().ok()?;
            let twice = (n + MARKED + a).checked_sub(b)?;
            need(n % 2 == 1 && a * b == 0 && twice % 2 == 0 && n <= 16000 && (n + MARKED) * p * p < 1 << 26)?;
            need(twice / 2 >= MARKED + WINDOW && twice / 2 + WINDOW <= n + MARKED)?;
            shape.push((n + MARKED, twice / 2));
        }
        for t in 1..cells.len() {
            let (a, b) = (&cells[t], &cells[t - 1]);
            let (s, u, y, c) = (a[0].saturating_sub(b[0]), b[0].saturating_sub(a[0]), a[2].checked_sub(b[2])?, b[1].checked_sub(a[1])?);
            let (q, y1) = ((y + s).checked_sub(u + c)? / 2, (u + c).min(y));
            need(
                (q == 0 || a[1] == 0)
                    && (c == 0 || b[2] == 0)
                    && MARKED + s + WINDOW <= shape[t].1
                    && MARKED + u + WINDOW <= shape[t - 1].1,
            )?;
            step.push(Step { s, u, c, y, y1, s1: u + c - y1, m: (y + y1) / 2, last: c + q });
        }
        need(cells[0][2] == 0 && cells.last()?[1] == 0 && n1 % 2 == 0 && n1 + n2 <= cells[0][0])?;
        need((1..1 << 24).contains(&samples) && samples % 64 == 0)?;
        let (f, group) = (Field::new(p as u8), p.pow(8).ilog2() as usize + 1);
        let (codec, strategy) = (Codec::new(f.p, group), Strategy::new(f, cells.len(), &nodes)?);
        Some(Params { f, shape, step, weight: [n1, n2], samples, runs, floor, cap, pack, spare: 48, strategy, codec, group, digest })
    }
    /// Bytes of a row of l symbols.
    pub(crate) fn row_bytes(&self, l: usize) -> usize {
        (l.div_ceil(8) * self.group).div_ceil(8)
    }
    pub(crate) fn chart(&self, t: usize) -> Chart {
        Chart::new(self.shape[t], 2 * self.shape[t].1 > self.shape[t].0)
    }
    pub(crate) fn reply_chart(&self, t: usize) -> Chart {
        let below = t.max(1) - 1;
        Chart::new((self.shape[below].0 + self.step[t].c, self.shape[below].1), self.chart(below).high)
    }
    /// The number of bodies that are sent at round t.
    pub(crate) fn pins(&self, t: usize) -> usize {
        if t + 1 == self.shape.len() {
            return self.pack[2];
        }
        self.runs / 2 + self.pack[0] + self.pack[1]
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
        (self.last_chart().d + HALF + 2) * self.row_bytes(l)
    }
    /// The chart of the code that Alice sends in step (b) of the final phase.
    pub(crate) fn last_chart(&self) -> Chart {
        Chart::new((self.shape[0].0 + HALF, self.shape[0].1), true)
    }
    pub(crate) fn pair_bytes(&self) -> usize {
        let s = self.last_chart();
        6 + WINDOW * self.row_bytes(s.free) + self.row_bytes(s.body) + 2 * self.row_bytes(s.values)
    }
}
