//! The strategy and the dialogues. This file is not constant time.
use super::{coins::Stream, field::*, params::*, run::*};
use crate::Error;

/// An inner node of the strategy.
#[derive(Clone, Default)]
pub(crate) struct Node {
    v: u8,
    /// The children for the outcomes closed, open-1 and open-0.
    next: [usize; 3],
    /// In units of 1/UNIT: gamma, phi, and the probability of m = 1 for five states of Bob's counters.
    chance: [u32; 7],
    /// For a last dialogue: kappa(x, 1) and kappa(x, 2) at the leaf after the outcome closed.
    keep: Option<[[f64; 2]; 2]>,
}
pub(crate) struct Strategy {
    /// series[start][i] is F^(i), where start is 0 if Alice sends the first element and 1 if Bob does.
    series: [Vec<Vec<u8>>; 2],
    /// The series 1 + Lambda.
    more: Vec<u8>,
    nodes: Vec<Node>,
}
/// The sums of the products B: for no positive counter, and for each positive counter and its value.
type Counters = (f64, [[f64; 14]; 2]);
const NONE: usize = u32::MAX as usize;
const UNIT: u32 = 4096;
impl Strategy {
    /// The rows are the lines of the strategy's file, without the number of the node.
    pub(crate) fn new(f: Field, rounds: usize, rows: &[Vec<usize>]) -> Option<Strategy> {
        let (n, mut lambda) = (rounds + 1, vec![0, f.p.div_ceil(2)]);
        for i in 2..n {
            lambda.push(f.mul(f.p / 2, f.reduce((1..i - 1).map(|j| lambda[j] as u32 * lambda[i - 1 - j] as u32).sum())));
        }
        let times =
            |a: &[u8], b: &[u8]| -> Vec<u8> { (0..n).map(|i| f.reduce((0..=i).map(|j| a[j] as u32 * b[i - j] as u32).sum())).collect() };
        // Division by 1 + Lambda, or by 1 - Lambda if sign is 255.
        let over = |a: &[u8], sign: u8| {
            (0..n).fold(vec![], |g: Vec<u8>, i| {
                let x = f.add(a[i], f.neg_if(!sign, f.reduce((1..=i).map(|j| lambda[j] as u32 * g[i - j] as u32).sum())));
                [g, vec![x]].concat()
            })
        };
        let one: Vec<u8> = (0..n).map(|i| (i == 0) as u8).collect();
        let series = [0, 1].map(|start| {
            (1..n + 1).fold(vec![if start == 0 { one.clone() } else { over(&one, 0) }], |mut all, j| {
                let (x, hers) = (times(&all[j - 1], &lambda), mask(((j + start + 1) % 2) as u8));
                all.push(over(&x, hers).iter().map(|x| f.neg_if(hers, *x)).collect());
                all
            })
        });
        let mut strategy =
            Strategy { series, more: (0..n).map(|i| lambda[i] + one[i]).collect(), nodes: vec![Node::default(); rows.len()] };
        (rows.iter().all(|r| r.len() == 12 && r[1] < 2 && r[5..].iter().all(|x| *x <= UNIT as usize))).then_some(())?;
        strategy.fill(rows, 1. / f.p as f64, 0, MARKED, [0.5; 2], (1., [[0.; 14]; 2])).map(|_| strategy)
    }
    /// The probability of m = 1.
    fn asks(n: &Node, counter: Option<(u8, usize)>) -> u32 {
        n.chance[counter.map_or(2, |(s, c)| 3 + 2 * (s == n.v) as usize + (c > 1) as usize)]
    }
    /// The numbers A_x and the sums of B after one more outcome.
    fn child(n: &Node, q: f64, a: [f64; 2], b: &Counters, outcome: usize) -> ([f64; 2], Counters) {
        let ([ga, ph], w, mut x) = ([0, 1].map(|i| n.chance[i] as f64 / UNIT as f64), n.v as usize, a);
        x[w] *= [1. - ga, 1. - q * (1. - ga), ga][outcome];
        x[1 - w] *= [1. - ph, ph, ph][outcome];
        let part = |counter, asked: bool| if asked { Self::asks(n, counter) } else { UNIT - Self::asks(n, counter) } as f64 / UNIT as f64;
        let mut y =
            (b.0 * part(None, outcome == 1), [0, 1].map(|s| core::array::from_fn(|c| b.1[s][c] * part(Some((s as u8, c)), outcome == 1))));
        if outcome == 0 {
            y.1[1 - w][1] += b.0 * part(None, true);
            (1..13).for_each(|c| y.1[1 - w][c + 1] += b.1[1 - w][c] * part(Some((1 - w as u8, c)), true));
        }
        (x, y)
    }
    /// Reads the subtree at node i, with 'left' dialogues to go, and balances its leaves.
    fn fill(&mut self, rows: &[Vec<usize>], q: f64, i: usize, left: usize, a: [f64; 2], b: Counters) -> Option<()> {
        let r = rows.get(i).filter(|r| r[0] == left)?;
        let mut n = Node {
            v: r[1] as u8,
            next: [r[2], r[3], r[4]].map(|j| if rows.get(j).is_some_and(|r| r[0] > 0) { j } else { NONE }),
            chance: core::array::from_fn(|j| r[5 + j] as u32),
            keep: None,
        };
        if left > 1 {
            self.nodes[i] = n.clone();
            return (0..3).filter(|c| n.next[*c] != NONE).try_for_each(|c| {
                let (x, y) = Self::child(&n, q, a, &b, c);
                self.fill(rows, q, n.next[c], left - 1, x, y)
            });
        }
        n.chance = [0, 0, UNIT, UNIT, UNIT, 0, 0];
        let (a, (_, b)) = Self::child(&n, q, a, &b, 0);
        let often = b.map(|x| x[2..].iter().sum::<f64>());
        let g = [0, 1].map(|s| a[s] * (often[s] + (r[5] >> s & 1) as f64 * b[s][1]));
        let g = Some(g[0].min(g[1])).filter(|g| *g > 0.)?;
        let keep = [0, 1].map(|s| [(g / a[s] - often[s]).max(0.) / b[s][1].max(1e-300), (g / a[s] / often[s].max(1e-300)).min(1.)]);
        n.keep = Some(keep);
        Some(self.nodes[i] = n)
    }
    /// The true values of the elements 0, .., T+1 of a dialogue, from the numbers x'_t and y'_t of its form.
    pub(crate) fn values(&self, f: Field, start: usize, x: &[u8], y: &[u8]) -> Vec<u8> {
        let d =
            |t: usize| f.add(f.add(y[t], f.neg(x[t])), f.neg(f.reduce((0..t).map(|j| self.more[j] as u32 * x[t - 1 - j] as u32).sum())));
        let d: Vec<u8> = (0..x.len()).rev().map(d).collect();
        self.series[start][..=x.len()].iter().map(|s| f.reduce(s.iter().zip(&d).map(|(a, b)| *a as u32 * *b as u32).sum())).collect()
    }
}
impl Params {
    /// The number T of a form.
    pub(crate) fn top(&self, form: usize) -> usize {
        self.shape.len() - 1 + form / HALF
    }
    /// The time slots of the short messages. For each form: Bob's g, T+2 elements, Alice's closed or open, Bob's m, Alice's discard.
    /// At the end Bob keeps or discards the run.
    pub(crate) fn slots(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        (0..MARKED).flat_map(|form| (0..self.top(form) + 6).map(move |slot| (form, slot))).chain([(MARKED, 0)])
    }
}
/// Form i at the marked entries x.
pub(crate) fn form_at(f: Field, x: &[u8], i: usize) -> u8 {
    f.add(x[i & !1], f.neg_if(mask(i as u8 & 1), x[i | 1]))
}
/// One party's side of the dialogues of one run.
pub(crate) struct Dialogues {
    pub(crate) alice: bool,
    pub(crate) live: bool,
    pub(crate) node: usize,
    coins: Stream,
    /// Bob: which counter is positive (2: both), and its value.
    counter: Option<(u8, usize)>,
    /// Of the current dialogue: 0 if Alice sends the first element and 1 if Bob does.
    pub(crate) start: usize,
    /// Bob's m or Alice's h.
    pub(crate) secret: usize,
    copies: bool,
    /// The part of the true values that this party can compute.
    own: Vec<u8>,
    /// Alice's numbers eta_l.
    noise: Vec<u8>,
    /// The messages so far.
    pub(crate) said: Vec<u8>,
}
impl Dialogues {
    pub(crate) fn new(party: &Party, run: &Run, alice: bool) -> Dialogues {
        let coins = Stream::new(&party.seed, 16, 0, run.number);
        Dialogues {
            alice,
            live: true,
            node: 0,
            coins,
            counter: None,
            start: 0,
            secret: 0,
            copies: false,
            own: vec![],
            noise: vec![],
            said: vec![],
        }
    }
    /// True with chance x / d.
    fn toss(&mut self, x: u32, d: u32) -> bool {
        (0..).map(|_| u32::from_le_bytes(self.coins.take(4).try_into().unwrap())).find(|y| *y < u32::MAX / d * d).unwrap() % d < x
    }
    /// Whether this party speaks at the slot.
    pub(crate) fn speaks(&self, par: &Params, form: usize, slot: usize) -> bool {
        let t = par.top(form);
        self.alice == if slot == 0 || slot > t + 2 { slot > 0 && (slot - t) % 2 == 1 } else { (slot - 1 + self.start) % 2 == 0 }
    }
    pub(crate) fn say(&mut self, par: &Params, run: &mut Run, form: usize, slot: usize) -> Result<u8, Error> {
        let (f, t, n) = (par.f, par.top(form), &par.strategy.nodes[self.node]);
        let x = match slot {
            0 if form == MARKED => {
                let chance = self.counter.map_or(0., |(s, c)| n.keep.unwrap()[s as usize & 1][(c > 1) as usize] * (s < 2) as u8 as f64);
                run.bit = self.counter.map_or(0, |b| b.0 & 1);
                (u64::from_le_bytes(self.coins.take(8).try_into().unwrap()) as f64 >= chance * 2f64.powi(64)) as u8
            }
            0 => {
                self.secret = (self.toss(Strategy::asks(n, self.counter), UNIT) && self.counter.is_none_or(|b| b.0 < 2)) as usize;
                (n.v as usize + self.secret) as u8 & 1 ^ run.parity[form]
            }
            1 if self.copies => {
                let mut x = [0];
                self.coins.symbols(f, &mut x)?;
                x[0]
            }
            _ if slot <= t + 2 => {
                let before = if self.copies { f.add(self.said[slot - 1], f.neg(self.own[slot - 2])) } else { 0 };
                f.add(f.add(self.own[slot - 1], before), if self.alice { self.noise[(slot - 1) / 2] } else { 0 })
            }
            _ if slot == t + 3 => (self.secret > 0 || self.said[t + 2] != 0) as u8,
            _ if slot == t + 4 => self.secret as u8 & self.said[t + 3],
            _ => (self.secret == 0 && self.said[t + 3] > self.said[t + 4]) as u8,
        };
        self.hear(par, run, form, slot, x).map(|_| x)
    }
    pub(crate) fn hear(&mut self, par: &Params, run: &Run, form: usize, slot: usize, x: u8) -> Result<(), Error> {
        let (f, t, n) = (par.f, par.top(form), &par.strategy.nodes[self.node]);
        if x >= if slot == 0 || slot > t + 2 { 2 } else { f.p } {
            return Err(Error::Malformed);
        }
        self.said.truncate(slot);
        self.said.push(x);
        if slot == 0 {
            if form == MARKED {
                return Ok(self.live = x == 0);
            }
            // Alice begins if v differs from M-1 modulo 2.
            let (v, sign) = (n.v, |t: usize| mask(x & t as u8 & 1));
            self.start = (v as usize + par.shape.len()) % 2;
            let (offset, m, at) = (form / HALF, par.shape.len(), |l: usize, i: usize| form_at(f, &run.x[l], i));
            let known = |l: usize| match (l > 0, self.alice, run.bit as usize == offset) {
                (true, ..) => at(l - offset, form),
                (_, true, true) => at(m + 1, form % HALF),
                (_, true, _) if offset == 0 => f.add(at(m, form), at(0, form)),
                _ => at(m, form),
            };
            let (mine, mut zero): (Vec<u8>, _) =
                ((0..=t).map(|l| f.neg_if(sign(l + !self.alice as usize), known(l))).collect(), vec![0; t + 1]);
            if !self.alice {
                return Ok((self.copies, self.own) = (self.secret == 1, par.strategy.values(f, self.start, &zero, &mine)));
            }
            zero[0] = f.neg_if(sign(1), form_at(f, &run.decoded, form % HALF));
            (self.copies, self.own) = (run.bit == v, par.strategy.values(f, self.start, &mine, &zero));
            let (ga, p, cap) = (n.chance[0], f.p as u32, t / 2 + 4);
            self.secret = self.toss(n.chance[!self.copies as usize], UNIT) as usize;
            while (1..cap).contains(&self.secret) && self.toss(ga * p, ga * p + (UNIT - ga) * (p - 1)) {
                self.secret += 1;
            }
            // eta_l = sum of u_s C(l+1, s) over s < h, by Pascal's rule.
            let mut c = vec![0; self.secret + 1];
            while self.secret > 0 && c[self.secret - 1] == 0 {
                self.coins.symbols(f, &mut c[..self.secret])?;
            }
            self.noise.clear();
            for _ in 0..cap - 2 {
                (0..self.secret).for_each(|s| c[s] = f.add(c[s], c[s + 1]));
                self.noise.push(c[0]);
            }
        } else if slot == t + 5 {
            let outcome = [0, 2 - self.said[t + 4] as usize][self.said[t + 3] as usize];
            if !self.alice && outcome == 0 && self.secret == 1 {
                self.counter = Some(self.counter.map_or((1 - n.v, 1), |(s, c)| (if s == 1 - n.v { s } else { 2 }, c + 1)));
            }
            self.live = x == 0 && if n.keep.is_some() { outcome == 0 } else { n.next[outcome] != NONE };
            if self.live && n.keep.is_none() {
                self.node = n.next[outcome];
            }
        }
        Ok(())
    }
}
