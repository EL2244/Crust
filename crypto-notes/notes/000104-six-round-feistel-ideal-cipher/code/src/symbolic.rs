//! The simulator for six rounds, its weakened forms, and its five-round analogue.
//! The list "es" is T'; its first "tlen" entries are T.
use crate::cipher::*;
use crate::names;
use crate::word::*;

/// A vector: a concrete word plus a set of formal variables (h is a linear fingerprint of the set).
#[derive(Clone, Copy, PartialEq)]
pub struct V {
    w: W,
    v: [u64; VL],
    h: u64,
}
impl V {
    fn word(w: W) -> V {
        V { w, v: [0; VL], h: 0 }
    }
    fn var(i: usize) -> V {
        let mut v = [0; VL];
        v[i / 64] = 1 << (i % 64);
        V { w: W::ZERO, v, h: mix(0xabcdef + i as u64) }
    }
    fn add(&self, o: &V) -> V {
        let mut r = *self;
        r.w = r.w ^ o.w;
        for i in 0..VL {
            r.v[i] ^= o.v[i]
        }
        r.h ^= o.h;
        r
    }
    fn fp(&self) -> u64 {
        self.w.fp() ^ self.h
    }
    fn concrete(&self) -> bool {
        self.v.iter().all(|&x| x == 0)
    }
    fn has(&self, i: usize) -> bool {
        self.v[i / 64] >> (i % 64) & 1 == 1
    }
    fn vars(&self) -> Vec<usize> {
        (0..64 * VL).filter(|&i| self.has(i)).collect()
    }
    fn show(&self) -> String {
        let mut s: Vec<String> = if self.w.is_zero() { vec![] } else { vec![names::show(self.w)] };
        for i in self.vars() {
            s.push(format!("v{}", i))
        }
        if s.is_empty() {
            "0".into()
        } else {
            s.join("+")
        }
    }
}
/// Round entry: c = [input, output].  Cipher entry (round = 0): c = [x0, x1, x_r, x_{r+1}].
struct Entry {
    round: usize,
    key: u8,
    c: Vec<V>,
}
#[derive(Clone, Copy)]
struct Fp {
    key: u8,
    i: u64,
    o: u64,
    hi: u64,
    ho: u64,
}

/// The rule by which choices are made.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Rule {
    First,
    Last,
    Random,
}
#[derive(Clone)]
pub struct Config {
    pub r: usize,
    /// five rounds only: rounds i such that every chain with entries of rounds i and i+1 is extended
    pub pairs: Vec<usize>,
    pub meet: bool,
    pub xor: bool,
    /// checks of the first and of the second kind; outer: the checks (u1, u2, u5) of the five-round analogue
    pub first: bool,
    pub second: bool,
    pub outer: bool,
    /// kinds[i]: chains in rounds i, i+1, i+2 are detected (5 = rounds 5,6,1 and 6 = rounds 6,1,2, which
    /// are detected by the checks of the second kind with a repeated entry)
    pub kinds: [bool; 7],
    /// restricts the checks of the second kind to those with a repeated entry
    pub repeated_only: bool,
    /// M = m0 * q^2, at most m1 * M^4 cipher queries
    pub m0: f64,
    pub m1: f64,
    pub rule: Rule,
    /// true: every check is decided by a query.  false: a check at a point where the cipher has
    /// not been sampled is taken to fail (it would succeed with probability about 2^-n).
    pub literal: bool,
    /// recompute every choice set from the definitions by exhaustive search and compare
    pub audit: bool,
    /// verify the claims of the example with any number of chains
    pub cross: bool,
    pub q: f64,
    /// practical bound on |T'|, far below M
    pub cap: usize,
}
impl Config {
    /// The simulator of the paper.
    pub fn six() -> Config {
        Config {
            r: 6,
            pairs: vec![],
            meet: true,
            xor: true,
            first: true,
            outer: false,
            second: true,
            kinds: [true; 7],
            repeated_only: false,
            m0: 393.0,
            m1: 3.0,
            rule: Rule::First,
            literal: true,
            audit: false,
            cross: false,
            q: 1000.0,
            cap: 200_000,
        }
    }
    pub fn five(variant: usize) -> Config {
        Config {
            r: 5,
            pairs: if variant == 1 { vec![] } else { vec![2, 3] },
            meet: false,
            xor: false,
            outer: true,
            second: false,
            ..Config::six()
        }
    }
    fn allow_outer(&self, m: bool) -> bool {
        self.outer && self.kinds[6 - m as usize]
    }
    fn allow_second(&self, m: bool, u: u32, v: u32) -> bool {
        self.second && if u == v { self.kinds[5 + m as usize] } else { !self.repeated_only }
    }
}
/// A check: form (0 first kind, 2 second kind, 1 five rounds only), orientation (true = mirror image), places.
type Check = (u8, bool, [u32; 4]);
/// A required point: rule (0 Length, 1 Meet, 2 Xor), round, two places a, b, and how the input is formed.
type Need = (u8, usize, u32, u32);
/// What is known about T': chains of length at least 3, instances of (Meet), checks that succeed,
/// cipher entries that are not on a complete chain, chains of length 6.
#[derive(Clone, Default)]
struct Cache {
    live: Vec<(u32, u32)>,
    meets: Vec<(bool, u32, u32)>,
    succ: Vec<Check>,
    wrap: Vec<u32>,
    full: Vec<Vec<u32>>,
}

pub struct Symbolic {
    pub cfg: Config,
    es: Vec<Entry>,
    f: Vec<Fp>,
    tlen: usize,
    scanned: usize,
    by: Vec<Vec<u32>>,
    map: Map<u64, u32>,
    base: Cache,
    cur: Cache,
    nv: usize,
    words: Rng,
    choice: Rng,
    foreign: Vec<u32>,
    seen: usize,
    fail: Option<&'static str>,
    pub stats: [u64; 10], // checks by form; completions in 2(b); (Length), (Meet), (Xor); largest l; completions of length 4
}
const NONE: u32 = u32::MAX;

impl Symbolic {
    pub fn new(cfg: Config, seed: u64) -> Symbolic {
        let r = cfg.r;
        Symbolic {
            cfg,
            es: vec![],
            f: vec![],
            tlen: 0,
            scanned: 0,
            by: vec![vec![]; r + 1],
            map: Map::default(),
            base: Cache::default(),
            cur: Cache::default(),
            nv: 0,
            words: Rng::new(seed),
            choice: Rng::new(!seed),
            foreign: vec![],
            seen: 0,
            fail: None,
            stats: [0; 10],
        }
    }
    fn p(&self, m: bool, i: usize) -> usize {
        if m {
            self.cfg.r + 1 - i
        } else {
            i
        }
    }
    #[inline]
    fn at(&self, round: usize, k: u8, f: u64) -> u32 {
        *self.map.get(&round_key(round, k, f)).unwrap_or(&NONE)
    }
    #[inline]
    fn cat(&self, fwd: bool, k: u8, a: u64, b: u64) -> u32 {
        *self.map.get(&cipher_key(fwd, k, a, b)).unwrap_or(&NONE)
    }
    fn inp(&self, u: u32) -> &V {
        &self.es[u as usize].c[0]
    }
    fn out(&self, u: u32) -> &V {
        &self.es[u as usize].c[1]
    }
    fn keys(e: &Entry) -> Vec<u64> {
        if e.round > 0 {
            vec![round_key(e.round, e.key, e.c[0].fp())]
        } else {
            vec![cipher_key(true, e.key, e.c[0].fp(), e.c[1].fp()), cipher_key(false, e.key, e.c[2].fp(), e.c[3].fp())]
        }
    }
    /// Appends an entry; false if the list is then not a table.
    fn push(&mut self, e: Entry) -> bool {
        let ks = Self::keys(&e);
        for k in &ks {
            if let Some(&j) = self.map.get(k) {
                let o = &self.es[j as usize];
                assert!(
                    o.round == e.round && o.key == e.key && (o.c[0] == e.c[0] || o.c[2] == e.c[2]),
                    "fingerprint collision"
                );
                return false;
            }
        }
        let n = self.es.len() as u32;
        for k in ks {
            self.map.insert(k, n);
        }
        self.by[e.round].push(n);
        self.f.push(Fp { key: e.key, i: e.c[0].fp(), o: e.c[1].fp(), hi: e.c[0].h, ho: e.c[1].h });
        if names::on() {
            println!("      T'[{}] = {}", n, Self::show(&e))
        }
        self.es.push(e);
        true
    }
    fn cut(&mut self, n: usize) -> Vec<Entry> {
        let rest = self.es.split_off(n);
        for e in &rest {
            for k in Self::keys(e) {
                self.map.remove(&k);
            }
            self.by[e.round].pop();
        }
        self.f.truncate(n);
        rest
    }
    fn show(e: &Entry) -> String {
        let k = ["", "'", "''"][e.key as usize];
        if e.round > 0 {
            format!("F{}{}({}) = {}", e.round, k, e.c[0].show(), e.c[1].show())
        } else {
            format!("E{}({}, {}) = ({}, {})", k, e.c[0].show(), e.c[1].show(), e.c[2].show(), e.c[3].show())
        }
    }
    fn show_check(&self, c: &Check) -> String {
        format!(
            "[{}]",
            c.2[..if c.0 == 2 { 4 } else { 3 }]
                .iter()
                .map(|&u| format!("F{}({})", self.es[u as usize].round, self.inp(u).show()))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
    fn fresh(&mut self) -> Result<V, &'static str> {
        if self.nv == 64 * VL {
            return Err("test limit: variables");
        }
        self.nv += 1;
        Ok(V::var(self.nv - 1))
    }
    fn pick(&mut self, n: usize) -> usize {
        match self.cfg.rule {
            Rule::First => 0,
            Rule::Last => n - 1,
            Rule::Random => self.choice.below(n),
        }
    }
    /// Entries of a round with the given key and place at most "last".
    fn upto(&self, round: usize, k: u8, last: u32) -> Vec<u32> {
        self.by[round].iter().copied().take_while(|&u| u <= last).filter(|&u| self.f[u as usize].key == k).collect()
    }

    // ---- checks ----
    /// Point (direction, key, two vectors) and target of a tuple.
    fn point(&self, c: &Check) -> (bool, u8, [V; 2], Option<V>) {
        let (form, m, u) = *c;
        let k = self.es[u[0] as usize].key;
        if form < 2 {
            let (a, b) = (self.inp(u[1]).add(self.out(u[0])), *self.inp(u[0]));
            (!m, k, if m { [b, a] } else { [a, b] }, if form == 1 { Some(*self.inp(u[2])) } else { None })
        } else {
            let (a, b) = (*self.inp(u[0]), self.out(u[0]).add(self.inp(u[1])).add(self.inp(u[2])).add(self.inp(u[3])));
            (m, k, if m { [b, a] } else { [a, b] }, Some(*self.inp(u[1])))
        }
    }
    /// Whether the tuple is a check of T' that succeeds; a check with a target queries the cipher.
    fn succeeds(&self, e: &mut Cipher, c: &Check) -> bool {
        let (fwd, k, z, t) = self.point(c);
        if !z[0].concrete() || !z[1].concrete() || t.map_or(false, |t| !t.concrete()) {
            return false;
        }
        if self.cat(fwd, k, z[0].fp(), z[1].fp()) != NONE {
            return false;
        }
        match t {
            None => true,
            Some(t) => e.sim(fwd, k, [z[0].w, z[1].w])[if fwd { 0 } else { 1 }] == t.w,
        }
    }
    /// Finds everything in which the round entry n is the latest entry.
    fn scan(&self, e: &mut Cipher, n: u32, c: &mut Cache) -> Result<(), &'static str> {
        let (r, round, fe) = (self.cfg.r, self.es[n as usize].round, self.f[n as usize]);
        let k = fe.key;
        let l: Vec<Vec<u32>> = (0..=r).map(|p| if p == 0 { vec![] } else { self.upto(p, k, n) }).collect();
        let f = &self.f;
        let old = |u: u32| u < n; // also false for NONE
        let mut triples: Vec<[u32; 3]> = vec![];
        if round + 2 <= r {
            for &u in &l[round + 1] {
                let t = self.at(round + 2, k, fe.i ^ f[u as usize].o);
                if old(t) {
                    triples.push([n, u, t])
                }
            }
        }
        if round >= 3 {
            for &u in &l[round - 1] {
                let t = self.at(round - 2, k, fe.i ^ f[u as usize].o);
                if old(t) {
                    triples.push([t, u, n])
                }
            }
        }
        if round >= 2 && round < r {
            for &u in &l[round - 1] {
                let t = self.at(round + 1, k, f[u as usize].i ^ fe.o);
                if old(t) {
                    triples.push([u, n, t])
                }
            }
        }
        for t in triples {
            let first = self.es[t[0] as usize].round;
            if !self.cfg.kinds[first] {
                continue;
            }
            c.live.push((t[0], t[1]));
            if self.cfg.first {
                for ck in [
                    (first == 1, (0, false, [t[0], t[1], t[2], 0])),
                    (first + 2 == r, (0, true, [t[2], t[1], t[0], 0])),
                ] {
                    if ck.0 && self.succeeds(e, &ck.1) {
                        c.succ.push(ck.1)
                    }
                }
            }
        }
        if self.cfg.pairs.contains(&round) {
            for &u in &l[round + 1] {
                c.live.push((n, u))
            }
        }
        if self.cfg.pairs.contains(&(round - 1)) {
            for &u in &l[round - 1] {
                c.live.push((u, n))
            }
        }
        let me = vec![n];
        for m in [false, true] {
            let role = |i: usize| -> &Vec<u32> {
                if self.p(m, i) == round {
                    &me
                } else {
                    &l[self.p(m, i)]
                }
            };
            let j = self.p(m, round);
            if self.cfg.meet {
                if j == 5 {
                    for &u2 in role(2) {
                        for &u4 in role(4) {
                            let u1 = self.at(self.p(m, 1), k, f[u2 as usize].o ^ f[u4 as usize].o ^ fe.i);
                            if old(u1) {
                                c.meets.push((m, u1, u2))
                            }
                        }
                    }
                } else if j == 1 || j == 2 || j == 4 {
                    for &u1 in role(1) {
                        for &u2 in role(2) {
                            for &u4 in role(4) {
                                if old(self.at(self.p(m, 5), k, f[u1 as usize].i ^ f[u2 as usize].o ^ f[u4 as usize].o))
                                {
                                    c.meets.push((m, u1, u2))
                                }
                            }
                        }
                    }
                }
            }
            if !self.cfg.literal {
                continue;
            }
            if self.cfg.allow_outer(m) && (j == 1 || j == 2 || j == r) {
                for &u1 in role(1) {
                    if f[u1 as usize].hi != 0 {
                        continue;
                    }
                    for &u2 in role(2) {
                        if f[u1 as usize].ho != f[u2 as usize].hi {
                            continue;
                        }
                        for &u6 in role(r) {
                            if f[u6 as usize].hi != 0 {
                                continue;
                            }
                            let ck = (1, m, [u1, u2, u6, 0]);
                            if self.succeeds(e, &ck) {
                                c.succ.push(ck)
                            }
                        }
                    }
                }
            }
            if self.cfg.second && (j == 1 || j == 5 || j == 6) {
                let ones = &l[self.p(m, 1)];
                let mut two: Vec<(u32, u32)> = vec![];
                if j == 1 {
                    for &u in ones {
                        two.push((n, u));
                        if u != n {
                            two.push((u, n))
                        }
                    }
                } else {
                    for &u in ones {
                        for &v in ones {
                            two.push((u, v))
                        }
                    }
                }
                two.retain(|&(u, v)| f[u as usize].hi == 0 && self.cfg.allow_second(m, u, v));
                for &u6 in role(6) {
                    if f[u6 as usize].hi != 0 {
                        continue;
                    }
                    for &u5 in role(5) {
                        for &(u1, v1) in &two {
                            if f[u6 as usize].ho ^ f[v1 as usize].hi != f[u5 as usize].hi {
                                continue;
                            }
                            let ck = (2, m, [u6, u1, v1, u5]);
                            if self.succeeds(e, &ck) {
                                c.succ.push(ck)
                            }
                        }
                    }
                    if e.pairs.len() > if L == 1 { 300_000 } else { 1_000_000 } {
                        return Err("test limit: cipher table");
                    }
                }
            }
        }
        Ok(())
    }
    /// Checks with a target that succeed, found from the points at which the cipher is already sampled.
    fn indexed(&mut self, e: &Cipher) -> Vec<Check> {
        while self.seen < e.pairs.len() {
            self.foreign.push(self.seen as u32);
            self.seen += 1
        }
        let (r, mut out) = (self.cfg.r, vec![]);
        let mut fo = std::mem::take(&mut self.foreign);
        fo.retain(|&i| {
            let p = &e.pairs[i as usize];
            self.cat(true, p.key, p.x[0].fp(), p.x[1].fp()) == NONE
        });
        for &i in &fo {
            let (p, y) = (&e.pairs[i as usize], e.inner_y(i as usize));
            let k = p.key;
            let ends = [self.at(1, k, p.x[1].fp()), self.at(r, k, y[0].fp())];
            if ends.contains(&NONE) {
                continue;
            }
            let next = [p.x[0].fp() ^ self.f[ends[0] as usize].o, y[1].fp() ^ self.f[ends[1] as usize].o];
            for m in [false, true] {
                let (a, b) = (m as usize, 1 - m as usize);
                if self.cfg.allow_outer(m) {
                    let u2 = self.at(self.p(m, 2), k, next[a]);
                    if u2 != NONE {
                        out.push((1, m, [ends[a], u2, ends[b], 0]))
                    }
                }
                if self.cfg.second {
                    for &v in &self.by[self.p(m, 1)] {
                        if self.f[v as usize].key != k || !self.cfg.allow_second(m, v, ends[a]) {
                            continue;
                        }
                        let u5 = self.at(self.p(m, 5), k, next[b] ^ self.f[ends[a] as usize].i ^ self.f[v as usize].i);
                        if u5 != NONE {
                            out.push((2, m, [ends[b], ends[a], v, u5]))
                        }
                    }
                }
            }
        }
        self.foreign = fo;
        out
    }

    // ---- chains ----
    /// The round entries met from a cipher entry: forward (rounds 1, 2, ..), backward (r, r-1, ..), complete?
    fn arms(&self, c: u32) -> (Vec<u32>, Vec<u32>, bool) {
        let (e, r) = (&self.es[c as usize], self.cfg.r);
        let walk = |m: bool, mut a: u64, mut b: u64| {
            let mut v = vec![];
            while v.len() < r {
                let u = self.at(self.p(m, v.len() + 1), e.key, b);
                if u == NONE {
                    break;
                }
                v.push(u);
                (a, b) = (b, a ^ self.f[u as usize].o)
            }
            (v, a, b)
        };
        let (fw, a, b) = walk(false, e.c[0].fp(), e.c[1].fp());
        if fw.len() == r && a == e.c[2].fp() && b == e.c[3].fp() {
            return (fw, vec![], true);
        }
        (fw, walk(true, e.c[3].fp(), e.c[2].fp()).0, false)
    }
    /// The round entries of the chain of the vertex between two entries, its first round, and
    /// whether it has a cipher entry.
    fn extend(&self, s: (u32, u32)) -> (Vec<u32>, usize, bool) {
        let (r, k, f) = (self.cfg.r, self.f[s.0 as usize].key, &self.f);
        let mut lo = self.es[s.0 as usize].round;
        let mut v = vec![s.0, s.1];
        while lo > 1 {
            let u = self.at(lo - 1, k, f[v[1] as usize].i ^ f[v[0] as usize].o);
            if u == NONE {
                break;
            }
            v.insert(0, u);
            lo -= 1
        }
        while lo + v.len() <= r {
            let n = v.len();
            let u = self.at(lo + n, k, f[v[n - 2] as usize].i ^ f[v[n - 1] as usize].o);
            if u == NONE {
                break;
            }
            v.push(u)
        }
        let n = v.len();
        let c = (lo == 1 && self.cat(true, k, f[v[1] as usize].i ^ f[v[0] as usize].o, f[v[0] as usize].i) != NONE)
            || (lo + n == r + 1
                && self.cat(false, k, f[v[n - 1] as usize].i, f[v[n - 2] as usize].i ^ f[v[n - 1] as usize].o) != NONE);
        (v, lo, c)
    }
    fn need_point(&self, n: &Need) -> (usize, u8, V) {
        let k = self.es[n.2 as usize].key;
        if n.0 < 2 {
            (n.1, k, self.inp(n.2).add(self.out(n.3)))
        } else {
            (n.1, k, self.es[n.2 as usize].c[if n.1 == 2 { 0 } else { 3 }].add(self.out(n.3)))
        }
    }
    fn required(&mut self, ones: &[(u32, u32, u32)]) -> Vec<Need> {
        let (r, mut out) = (self.cfg.r, vec![]);
        let live = std::mem::take(&mut self.cur.live);
        let mut seen: Map<(u32, u32), ()> = Map::default();
        for s in live {
            let (v, lo, cipher) = self.extend(s);
            if cipher {
                continue;
            } // complete, since T' is admissible
            let n = v.len();
            if n == r {
                if !self.cur.full.contains(&v) {
                    self.cur.full.push(v)
                }
                continue;
            }
            if seen.insert((v[0], v[1]), ()).is_some() {
                continue;
            }
            self.cur.live.push(s);
            if lo > 1 {
                out.push((0, lo - 1, v[1], v[0]))
            }
            if lo + n <= r {
                out.push((0, lo + n, v[n - 2], v[n - 1]))
            }
        }
        let mut meets = std::mem::take(&mut self.cur.meets);
        meets.retain(|&(m, a, b)| {
            self.at(self.p(m, 3), self.f[a as usize].key, self.f[a as usize].i ^ self.f[b as usize].o) == NONE
        });
        for &(m, a, b) in &meets {
            out.push((1, self.p(m, 3), a, b))
        }
        self.cur.meets = meets;
        if self.cfg.xor {
            for &(c, u1, u6) in ones {
                for m in [false, true] {
                    let (near, far) = if m { (u6, u1) } else { (u1, u6) };
                    let (e, k) = (&self.es[c as usize], self.f[c as usize].key);
                    let s = e.c[if m { 0 } else { 3 }].fp() ^ self.f[far as usize].o ^ self.f[near as usize].i;
                    if self.by[self.p(m, 1)].iter().any(|&v| {
                        self.f[v as usize].key == k && self.at(self.p(m, 5), k, s ^ self.f[v as usize].i) != NONE
                    }) {
                        out.push((2, self.p(m, 5), c, far))
                    }
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }
    fn add(&mut self, e: &mut Cipher, new: Vec<Entry>) -> Result<(), &'static str> {
        for x in new {
            if !self.push(x) {
                return Err("error: T' is not a table");
            }
            let mut c = std::mem::take(&mut self.cur);
            let s = self.scan(e, self.es.len() as u32 - 1, &mut c);
            self.cur = c;
            s?
        }
        let m = self.cfg.m0 * self.cfg.q.powi(2);
        if self.es.len() as f64 > m {
            return Err("abort (Size)");
        }
        if e.sim_queries as f64 > self.cfg.m1 * m.powi(4) {
            return Err("abort (Queries)");
        }
        if self.es.len() > self.cfg.cap {
            return Err("test limit: size of T'");
        }
        Ok(())
    }

    fn run(&mut self, e: &mut Cipher, round: usize, key: u8, x: W) -> Result<(), &'static str> {
        let (r, tr) = (self.cfg.r, names::on());
        let mut base = std::mem::take(&mut self.base);
        for n in self.scanned..self.tlen {
            if self.es[n].round > 0 {
                self.scan(e, n as u32, &mut base)?
            }
        }
        self.base = base;
        let start = self.tlen;
        'one: loop {
            // instruction 1
            self.cut(self.tlen);
            self.nv = 0;
            self.cur = self.base.clone();
            if tr {
                println!("    instruction 1")
            }
            let v = self.fresh()?;
            self.add(e, vec![Entry { round, key, c: vec![V::word(x), v] }])?;
            loop {
                // instruction 2(a)
                let mut cs: Vec<Check> = self
                    .cur
                    .succ
                    .iter()
                    .copied()
                    .filter(|c| {
                        let (d, k, z, _) = self.point(c);
                        self.cat(d, k, z[0].fp(), z[1].fp()) == NONE
                    })
                    .collect();
                if !self.cfg.literal {
                    cs.extend(self.indexed(e))
                }
                cs.sort();
                if self.cfg.audit {
                    assert!(cs == self.audit_checks(e), "audit: checks")
                }
                if !cs.is_empty() {
                    if tr {
                        println!(
                            "    checks that succeed: {}",
                            cs.iter().map(|c| self.show_check(c)).collect::<Vec<_>>().join(", ")
                        )
                    }
                    let c = cs[self.pick(cs.len())];
                    assert!(self.succeeds(e, &c));
                    let (d, k, z, _) = self.point(&c);
                    let a = e.sim(d, k, [z[0].w, z[1].w]).map(V::word);
                    self.stats[c.0 as usize] += 1;
                    if tr {
                        println!("    2(a): check {}; T' is discarded and T gets", self.show_check(&c))
                    }
                    self.cut(self.tlen);
                    let comp = if d { vec![z[0], z[1], a[0], a[1]] } else { vec![a[0], a[1], z[0], z[1]] };
                    if !self.push(Entry { round: 0, key: k, c: comp }) {
                        return Err("error: T is not a table");
                    }
                    self.base.wrap.push(self.tlen as u32);
                    self.tlen += 1;
                    continue 'one;
                }
                // instruction 2(b)
                let (mut fill, mut ones, mut admissible) = (vec![], vec![], true);
                for c in std::mem::take(&mut self.cur.wrap) {
                    let (fw, bw, complete) = self.arms(c);
                    if complete {
                        continue;
                    }
                    self.cur.wrap.push(c);
                    let n = fw.len() + bw.len();
                    if n > 2 {
                        admissible = false
                    }
                    if fw.len() == 1 && bw.len() == 1 {
                        ones.push((c, fw[0], bw[0]))
                    }
                    if n >= 3 && n <= r - 2 {
                        fill.push((c, fw, bw))
                    }
                }
                if self.cfg.audit {
                    self.audit_wraparound(&fill.iter().map(|f| f.0).collect::<Vec<_>>(), admissible)
                }
                if !fill.is_empty() {
                    let (c, fw, bw) = fill.swap_remove(self.pick(fill.len()));
                    let (k, al, be) = (self.es[c as usize].key, fw.len(), bw.len());
                    let mut xs: Vec<Option<V>> = vec![None; r + 2];
                    for (j, i) in [0, 1, r, r + 1].into_iter().enumerate() {
                        xs[i] = Some(self.es[c as usize].c[j])
                    }
                    for i in 1..=al {
                        assert!(xs[i].unwrap() == *self.inp(fw[i - 1]));
                        xs[i + 1] = Some(xs[i - 1].unwrap().add(self.out(fw[i - 1])))
                    }
                    for j in 0..be {
                        let i = r - j;
                        assert!(xs[i].unwrap() == *self.inp(bw[j]));
                        xs[i - 1] = Some(xs[i + 1].unwrap().add(self.out(bw[j])))
                    }
                    for i in 0..r + 2 {
                        if xs[i].is_none() {
                            xs[i] = Some(self.fresh()?)
                        }
                    }
                    let mut new: Vec<Entry> = (al + 1..=r - be)
                        .map(|i| Entry {
                            round: i,
                            key: k,
                            c: vec![xs[i].unwrap(), xs[i - 1].unwrap().add(&xs[i + 1].unwrap())],
                        })
                        .collect();
                    match self.cfg.rule {
                        Rule::First => {}
                        Rule::Last => new.reverse(),
                        Rule::Random => self.choice.shuffle(&mut new),
                    }
                    self.stats[3] += 1;
                    self.stats[8] += (al + be == 4) as u64;
                    if tr {
                        println!("    2(b): the wraparound chain of T'[{}], of type ({},{}), is completed", c, al, be)
                    }
                    self.add(e, new)?;
                    continue;
                }
                // instruction 2(c)
                if !admissible {
                    return Err("abort (Admissibility)");
                }
                let need = self.required(&ones);
                if self.cfg.audit {
                    self.audit_required(&need)
                }
                if need.is_empty() {
                    break 'one;
                }
                if tr {
                    println!(
                        "    required: {}",
                        need.iter()
                            .map(|n| {
                                let z = self.need_point(n);
                                format!("({}) F{}({})", ["Length", "Meet", "Xor"][n.0 as usize], z.0, z.2.show())
                            })
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
                let n = need[self.pick(need.len())];
                let (p, k, z) = self.need_point(&n);
                self.stats[4 + n.0 as usize] += 1;
                if tr {
                    println!("    2(c): required by ({})", ["Length", "Meet", "Xor"][n.0 as usize])
                }
                let v = self.fresh()?;
                self.add(e, vec![Entry { round: p, key: k, c: vec![z, v] }])?;
            }
        }
        // instruction 3
        let mut chains = std::mem::take(&mut self.cur.full);
        chains.sort();
        let l = chains.len();
        self.stats[7] = self.stats[7].max(l as u64);
        let sides: Vec<[V; 4]> = chains
            .iter()
            .map(|v| {
                for i in 1..r - 1 {
                    assert!(self.inp(v[i - 1]).add(self.inp(v[i + 1])) == *self.out(v[i]))
                }
                [
                    self.inp(v[1]).add(self.out(v[0])),
                    *self.inp(v[0]),
                    *self.inp(v[r - 1]),
                    self.inp(v[r - 2]).add(self.out(v[r - 1])),
                ]
            })
            .collect();
        if tr {
            for (j, s) in sides.iter().enumerate() {
                let xs: Vec<String> = std::iter::once(&s[0])
                    .chain(chains[j].iter().map(|&u| self.inp(u)))
                    .chain([&s[3]])
                    .map(|x| x.show())
                    .collect();
                println!("    chain C{}: {}", j, xs.join(" | "))
            }
        }
        // A side is independent iff neither of its vectors occurs in a linear relation modulo W
        // among the sides of the remaining chains.
        if self.cfg.cross && l > 0 {
            self.audit_cross(&chains, &sides)?
        }
        let mut rel = relations(&sides);
        let mut left: Vec<usize> = (0..l).collect();
        let mut order: Vec<(usize, usize)> = vec![];
        while !left.is_empty() {
            let mut used = vec![0u64; (4 * l + 63) / 64];
            for x in &rel {
                for i in 0..used.len() {
                    used[i] |= x[i]
                }
            }
            let free = |b: usize| used[b / 64] >> (b % 64) & 3 == 0;
            let cand: Vec<(usize, usize)> =
                left.iter().flat_map(|&j| [(j, 0), (j, 2)]).filter(|&(j, s)| free(4 * j + s)).collect();
            if self.cfg.audit {
                for &j in &left {
                    for s in [0, 2] {
                        assert!(cand.contains(&(j, s)) == independent(&sides, &left, j, s), "audit: sides")
                    }
                }
            }
            if cand.is_empty() {
                if tr {
                    for x in &rel {
                        let t: Vec<String> = (0..4 * l)
                            .filter(|b| x[b / 64] >> (b % 64) & 1 == 1)
                            .map(|b| format!("x{}(C{})", [0, 1, r, r + 1][b % 4], b / 4))
                            .collect();
                        println!("    relation modulo W: {} = 0", t.join(" + "))
                    }
                }
                return Err("abort (Independence)");
            }
            if tr {
                println!(
                    "    independent sides: {}",
                    cand.iter()
                        .map(|&(j, s)| format!("{} of C{}", ["plaintext", "", "ciphertext"][s], j))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
            let (j, s) = cand[self.pick(cand.len())];
            if tr {
                let private = |t: usize| {
                    sides[j][t]
                        .vars()
                        .into_iter()
                        .filter(|&v| left.iter().all(|&o| (0..4).all(|u| (o, u) == (j, t) || !sides[o][u].has(v))))
                        .map(|v| format!("v{}", v))
                        .next()
                        .unwrap_or("(a combination)".into())
                };
                println!(
                    "    3: Z{} = C{}, {}; variables that occur in no other remaining vector: {}, {}",
                    left.len(),
                    j,
                    if s == 0 { "plaintext" } else { "ciphertext" },
                    private(s),
                    private(s + 1)
                )
            }
            left.retain(|&o| o != j);
            order.push((j, s));
            for b in 4 * j..4 * j + 4 {
                if let Some(i) = rel.iter().position(|x| x[b / 64] >> (b % 64) & 1 == 1) {
                    let y = rel.swap_remove(i);
                    for x in rel.iter_mut() {
                        if x[b / 64] >> (b % 64) & 1 == 1 {
                            for i in 0..y.len() {
                                x[i] ^= y[i]
                            }
                        }
                    }
                }
            }
        }
        let ks: Vec<u8> = chains.iter().map(|v| self.es[v[0] as usize].key).collect();
        // instruction 4
        let mut om = Assignment { rows: vec![None; self.nv] };
        for &(j, s) in order.iter().rev() {
            let o = 2 - s;
            let z = [om.random(&sides[j][o], &mut self.words), om.random(&sides[j][o + 1], &mut self.words)];
            let a = e.sim(o == 0, ks[j], z);
            om.set(&sides[j][s], a[0]);
            om.set(&sides[j][s + 1], a[1]);
        }
        let mut rest = self.cut(self.tlen);
        for j in 0..l {
            rest.push(Entry { round: 0, key: ks[j], c: sides[j].to_vec() })
        }
        for x in rest.iter_mut() {
            for c in x.c.iter_mut() {
                *c = V::word(om.random(c, &mut self.words))
            }
        }
        let quiet = names::pause();
        let ok = rest.into_iter().all(|x| self.push(x));
        names::resume(quiet);
        if !ok {
            return Err("abort (Collision)");
        }
        if tr {
            println!("    4: solved; |T| = {}, cipher queries so far {}", self.es.len(), e.sim_queries)
        }
        self.tlen = self.es.len();
        self.scanned = start;
        self.base = Cache { wrap: std::mem::take(&mut self.cur.wrap), ..Cache::default() };
        Ok(())
    }

    // ---- exhaustive recomputation from the definitions (small lists only) ----
    fn slow_round(&self, round: usize, k: u8, x: &V) -> Option<usize> {
        self.es.iter().position(|e| e.round == round && e.key == k && e.c[0] == *x)
    }
    /// One edge from a vertex, forward or backward.
    fn slow_step(&self, s: &(usize, u8, V, V), fwd: bool) -> Option<(usize, (usize, u8, V, V))> {
        let (i, k, a, b, r) = (s.0, s.1, s.2, s.3, self.cfg.r);
        if fwd && i < r {
            self.slow_round(i + 1, k, &b).map(|u| (u, (i + 1, k, b, a.add(&self.es[u].c[1]))))
        } else if !fwd && i > 0 {
            self.slow_round(i, k, &a).map(|u| (u, (i - 1, k, b.add(&self.es[u].c[1]), a)))
        } else {
            let (f, t) = if fwd { (2, 0) } else { (0, 2) };
            self.es
                .iter()
                .position(|e| e.round == 0 && e.key == k && e.c[f] == a && e.c[f + 1] == b)
                .map(|u| (u, (r - i, k, self.es[u].c[t], self.es[u].c[t + 1])))
        }
    }
    /// The chain of a vertex: the entries on it, whether it is a cycle, its first and last vertex.
    fn slow_chain(&self, s: (usize, u8, V, V)) -> (Vec<usize>, bool, (usize, u8, V, V), (usize, u8, V, V)) {
        let (mut edges, mut a, mut b) = (vec![], s, s);
        while let Some((u, t)) = self.slow_step(&b, true) {
            edges.push(u);
            b = t;
            if b == s {
                return (edges, true, s, s);
            }
        }
        while let Some((u, t)) = self.slow_step(&a, false) {
            edges.insert(0, u);
            a = t
        }
        (edges, false, a, b)
    }
    fn audit_checks(&self, e: &mut Cipher) -> Vec<Check> {
        let (mut out, r) = (vec![], self.cfg.r);
        for m in [false, true] {
            for k in 0..3u8 {
                let l = |i: usize| self.upto(self.p(m, i), k, NONE);
                for &u1 in &l(1) {
                    for &u2 in &l(2) {
                        if self.cfg.first && self.cfg.kinds[if m { r - 2 } else { 1 }] {
                            for &u3 in &l(3) {
                                if self.inp(u1).add(self.out(u2)) == *self.inp(u3) {
                                    out.push((0, m, [u1, u2, u3, 0]))
                                }
                            }
                        }
                        if self.cfg.allow_outer(m) {
                            for &u6 in &l(r) {
                                out.push((1, m, [u1, u2, u6, 0]))
                            }
                        }
                    }
                }
                if self.cfg.second {
                    for &u6 in &l(6) {
                        for &u1 in &l(1) {
                            for &v1 in &l(1) {
                                for &u5 in &l(5) {
                                    if self.cfg.allow_second(m, u1, v1) {
                                        out.push((2, m, [u6, u1, v1, u5]))
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        out.retain(|c| self.succeeds(e, c));
        out.sort();
        out
    }
    /// Every chain is some Z_ij, and in the whole set and in random subsets the side named in the example is independent.
    fn audit_cross(&mut self, chains: &[Vec<u32>], sides: &[[V; 4]]) -> Result<(), &'static str> {
        let c = self.f[self.by[2][0] as usize];
        if self.by[1].len() < self.by[3].len() {
            return Err("error: another entry of round 3");
        }
        let ys: Vec<u32> =
            (0..self.by[3].len()).map(|j| self.at(3, 0, self.f[self.by[1][j] as usize].i ^ c.o)).collect();
        if ys.contains(&NONE) {
            return Err("error: another entry of round 3");
        }
        let zs: Vec<u32> = ys.iter().map(|&y| self.at(4, 0, c.i ^ self.f[y as usize].o)).collect();
        if zs.contains(&NONE) || zs.len() != self.by[4].len() {
            return Err("error: another entry of round 4");
        }
        let ij: Vec<(usize, usize)> = chains
            .iter()
            .map(|v| (ys.iter().position(|&y| y == v[2]).unwrap(), zs.iter().position(|&z| z == v[3]).unwrap()))
            .collect();
        for t in 0..8 {
            let set: Vec<usize> = (0..ij.len()).filter(|_| t == 0 || self.choice.chance(1, 2)).collect();
            let Some(l) = set.iter().map(|&o| ij[o].0.max(ij[o].1)).max() else { continue };
            let first = set.iter().any(|&o| ij[o].1 == l);
            for &o in &set {
                if (if first { ij[o].1 } else { ij[o].0 }) == l
                    && !independent(sides, &set, o, if first { 2 } else { 0 })
                {
                    return Err("error: the named side is not independent");
                }
            }
        }
        Ok(())
    }
    fn audit_wraparound(&self, fill: &[u32], admissible: bool) {
        let (mut f, mut ok, r) = (vec![], true, self.cfg.r);
        for (u, e) in self.es.iter().enumerate() {
            if e.round == 0 {
                let (edges, cycle, _, _) = self.slow_chain((0, e.key, e.c[0], e.c[1]));
                let n = edges.iter().filter(|&&u| self.es[u].round > 0).count();
                if cycle {
                    ok &= edges.len() == r + 1
                } else {
                    ok &= n <= 2;
                    if n >= 3 && n <= r - 2 {
                        f.push(u as u32)
                    }
                }
            }
        }
        assert!(f == fill && ok == admissible, "audit: wraparound chains");
    }
    fn audit_required(&self, need: &[Need]) {
        let (mut pts, mut full, r) = (vec![], vec![], self.cfg.r);
        let mut vertices = vec![];
        for a in &self.es {
            if a.round == 0 {
                vertices.push((0, a.key, a.c[0], a.c[1]))
            } else {
                for b in &self.es {
                    if b.round == a.round + 1 && a.key == b.key {
                        vertices.push((a.round, a.key, a.c[0], b.c[0]))
                    }
                }
            }
        }
        for s in vertices {
            let (edges, cycle, a, b) = self.slow_chain(s);
            if cycle {
                continue;
            }
            let ps: Vec<usize> = edges.iter().map(|&u| self.es[u].round).collect();
            let n = ps.iter().filter(|&&p| p > 0).count();
            if n == r && !full.contains(&edges) {
                full.push(edges.clone())
            }
            let three = n >= 3 && (self.cfg.kinds == [true; 7] || (0..n - 2).any(|i| self.cfg.kinds[ps[i]]));
            if three || self.cfg.pairs.iter().any(|p| ps.contains(p) && ps.contains(&(p + 1))) {
                if a.0 > 0 {
                    pts.push((a.0, s.1, a.2))
                }
                if b.0 < r {
                    pts.push((b.0 + 1, s.1, b.3))
                }
            }
            if self.cfg.xor && ps == [6, 0, 1] {
                for (m, p, x, y) in [(false, 5, a.2, b.2), (true, 2, b.3, a.3)] {
                    for &u in &self.upto(self.p(m, 1), s.1, NONE) {
                        for &v in &self.upto(self.p(m, 5), s.1, NONE) {
                            if x.add(&y) == self.inp(u).add(self.inp(v)) {
                                pts.push((p, s.1, x))
                            }
                        }
                    }
                }
            }
        }
        if self.cfg.meet {
            for m in [false, true] {
                for k in 0..3u8 {
                    let l = |i: usize| self.upto(self.p(m, i), k, NONE);
                    for &u1 in &l(1) {
                        for &u2 in &l(2) {
                            let x = self.inp(u1).add(self.out(u2));
                            for &u4 in &l(4) {
                                for &u5 in &l(5) {
                                    if x == self.out(u4).add(self.inp(u5))
                                        && self.slow_round(self.p(m, 3), k, &x).is_none()
                                    {
                                        pts.push((self.p(m, 3), k, x))
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let mine: Vec<_> = need.iter().map(|n| self.need_point(n)).collect();
        assert!(mine.iter().all(|p| pts.contains(p)) && pts.iter().all(|p| mine.contains(p)), "audit: required points");
        let mut found: Vec<Vec<usize>> = self.cur.full.iter().map(|v| v.iter().map(|&u| u as usize).collect()).collect();
        found.sort();
        full.sort();
        assert!(full == found, "audit: chains of full length");
    }
}

fn reduce(rows: &[Option<V>], f: &V) -> V {
    let (mut g, mut rest) = (*f, [0u64; VL]);
    for i in 0..VL {
        while g.v[i] != 0 {
            let b = g.v[i].trailing_zeros() as usize;
            match &rows[64 * i + b] {
                Some(row) => g = g.add(row),
                None => {
                    rest[i] |= 1 << b;
                    g.v[i] ^= 1 << b
                }
            }
        }
    }
    g.v = rest;
    g
}
fn lowest(g: &V) -> usize {
    let i = g.v.iter().position(|&x| x != 0).unwrap();
    64 * i + g.v[i].trailing_zeros() as usize
}
/// An assignment, kept as an echelon basis of its kernel.
struct Assignment {
    rows: Vec<Option<V>>,
}
impl Assignment {
    fn set(&mut self, f: &V, a: W) {
        let mut g = reduce(&self.rows, f);
        assert!(!g.concrete(), "side lies in the domain");
        g.w = g.w ^ a;
        self.rows[lowest(&g)] = Some(g)
    }
    fn random(&mut self, f: &V, rng: &mut Rng) -> W {
        let g = reduce(&self.rows, f);
        if g.concrete() {
            g.w
        } else {
            let a = rng.word();
            self.set(f, a);
            a
        }
    }
}
/// A basis of the linear relations modulo W among the 4l side vectors.
fn relations(sides: &[[V; 4]]) -> Vec<Vec<u64>> {
    let n = 4 * sides.len();
    let mut rows: Map<usize, ([u64; VL], Vec<u64>)> = Map::default();
    let mut out = vec![];
    for b in 0..n {
        let (mut v, mut c) = (sides[b / 4][b % 4].v, vec![0u64; (n + 63) / 64]);
        c[b / 64] |= 1 << (b % 64);
        loop {
            let Some(i) = v.iter().rposition(|&x| x != 0) else {
                out.push(c);
                break;
            };
            let p = 64 * i + 63 - v[i].leading_zeros() as usize;
            match rows.get(&p) {
                Some(row) => {
                    for i in 0..VL {
                        v[i] ^= row.0[i]
                    }
                    for i in 0..c.len() {
                        c[i] ^= row.1[i]
                    }
                }
                None => {
                    rows.insert(p, (v, c));
                    break;
                }
            }
        }
    }
    out
}
/// The definition of an independent side, by elimination.
fn independent(sides: &[[V; 4]], left: &[usize], j: usize, s: usize) -> bool {
    let mut rows: Vec<Option<V>> = vec![None; 64 * VL];
    let mut put = |f: &V| {
        let g = reduce(&rows, f);
        if g.concrete() {
            false
        } else {
            rows[lowest(&g)] = Some(g);
            true
        }
    };
    for &o in left {
        for t in 0..4 {
            if o != j || t / 2 != s / 2 {
                put(&sides[o][t]);
            }
        }
    }
    put(&sides[j][s]) && put(&sides[j][s + 1])
}

impl Simulator for Symbolic {
    fn query(&mut self, e: &mut Cipher, i: usize, k: u8, x: W) -> W {
        if i > self.cfg.r {
            return e.extra(i, k, &x);
        }
        if self.fail.is_none() && self.at(i, k, x.fp()) == NONE {
            if let Err(s) = self.run(e, i, k, x) {
                if names::on() {
                    println!("    ABORT: {}", s)
                }
                self.fail = Some(s)
            }
        }
        if self.fail.is_some() {
            return W::ZERO;
        }
        let u = self.at(i, k, x.fp());
        assert!(self.inp(u).w == x);
        self.out(u).w
    }
    fn failure(&self) -> Option<&'static str> {
        self.fail
    }
    fn sizes(&self) -> Vec<usize> {
        self.by.iter().map(|v| v.len()).collect()
    }
    fn stats(&self) -> [u64; 10] {
        self.stats
    }
}
