//! Distinguishers as scripts whose queries are sums of earlier words, and the test that compares two worlds.
use crate::cipher::*;
use crate::earlier::*;
use crate::names;
use crate::symbolic::*;
use crate::word::*;

/// A sum of words; word 2i + j is the j-th word produced by operation i.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct X(pub Vec<u32>);
impl std::ops::Add for &X {
    type Output = X;
    fn add(self, o: &X) -> X {
        let mut v: Vec<u32> = self
            .0
            .iter()
            .filter(|a| !o.0.contains(a))
            .chain(o.0.iter().filter(|a| !self.0.contains(a)))
            .copied()
            .collect();
        v.sort();
        X(v)
    }
}
impl std::ops::Add<&X> for X {
    type Output = X;
    fn add(self, o: &X) -> X {
        &self + o
    }
}
#[derive(Clone, Debug)]
pub enum Op {
    Seed,
    F(usize, u8, X),
    E(bool, u8, X, X),
}
#[derive(Clone, Default)]
pub struct Script {
    pub r: usize,
    pub ops: Vec<Op>,
    pub names: Vec<(String, X)>,
    /// vertices (level, key, two words) whose chains are evaluated at the end
    pub vertices: Vec<(usize, u8, X, X)>,
    /// the sum that the original attack tests for zero, if it has one
    pub test: Option<X>,
    pub key: u8,
}
impl Script {
    pub fn new(r: usize) -> Script {
        Script { r, ..Default::default() }
    }
    fn op(&mut self, o: Op) -> u32 {
        self.ops.push(o);
        2 * (self.ops.len() as u32 - 1)
    }
    pub fn name(&mut self, n: &str, x: X) -> X {
        if !n.is_empty() {
            self.names.push((n.into(), x.clone()))
        }
        x
    }
    pub fn seed(&mut self, n: &str) -> X {
        let i = self.op(Op::Seed);
        self.name(n, X(vec![i]))
    }
    pub fn f(&mut self, i: usize, x: &X) -> X {
        X(vec![self.op(Op::F(i, self.key, x.clone()))])
    }
    /// n := a + F_i(x)
    pub fn step(&mut self, n: &str, a: &X, i: usize, x: &X) -> X {
        let y = self.f(i, x);
        self.name(n, a + &y)
    }
    pub fn e(&mut self, fwd: bool, a: &X, b: &X, n0: &str, n1: &str) -> (X, X) {
        let i = self.op(Op::E(fwd, self.key, a.clone(), b.clone()));
        (self.name(n0, X(vec![i])), self.name(n1, X(vec![i + 1])))
    }
    pub fn queries(&self) -> usize {
        self.ops.iter().filter(|o| matches!(o, Op::F(..) | Op::E(..))).count()
    }
    pub fn mirror(&self) -> Script {
        let m = |x: &X| {
            let mut v: Vec<u32> =
                x.0.iter().map(|&w| if let Op::E(..) = self.ops[w as usize / 2] { w ^ 1 } else { w }).collect();
            v.sort();
            X(v)
        };
        Script {
            r: self.r,
            key: self.key,
            test: self.test.as_ref().map(m),
            ops: self
                .ops
                .iter()
                .map(|o| match o {
                    Op::F(i, k, x) => Op::F(self.r + 1 - i, *k, m(x)),
                    Op::E(d, k, a, b) => Op::E(!d, *k, m(b), m(a)),
                    o => o.clone(),
                })
                .collect(),
            names: self.names.iter().map(|(n, x)| (n.clone(), m(x))).collect(),
            vertices: self.vertices.iter().map(|(i, k, a, b)| (self.r - i, *k, m(b), m(a))).collect(),
        }
    }
    /// One copy of the queries for each key, interleaved; the copies share the seeds.  If mixed, a query
    /// of a copy may use the answers of another copy.
    pub fn under_keys(&self, keys: usize, mixed: bool, g: &mut Rng) -> Script {
        let mut t = Script::new(self.r);
        for o in &self.ops {
            for k in 0..keys {
                let from = if mixed && g.chance(1, 6) { g.below(keys) } else { k };
                let m = |x: &X| {
                    let mut v: Vec<u32> =
                        x.0.iter()
                            .map(|&w| {
                                let i = w as usize / 2;
                                (2 * (keys * i + if let Op::Seed = self.ops[i] { 0 } else { from })) as u32 + w % 2
                            })
                            .collect();
                    v.sort();
                    X(v)
                };
                t.ops.push(match o {
                    Op::F(i, _, x) => Op::F(*i, k as u8, m(x)),
                    Op::E(d, _, a, b) => Op::E(*d, k as u8, m(a), m(b)),
                    o => o.clone(),
                })
            }
        }
        t
    }
    pub fn deps(&self, i: usize) -> Vec<usize> {
        match &self.ops[i] {
            Op::F(_, _, x) => x.0.clone(),
            Op::E(_, _, a, b) => [a.0.clone(), b.0.clone()].concat(),
            _ => vec![],
        }
        .iter()
        .map(|&w| w as usize / 2)
        .collect()
    }
    pub fn natural(&self) -> Vec<usize> {
        (0..self.ops.len()).collect()
    }
    fn ready(&self, done: &[bool]) -> Vec<usize> {
        (0..self.ops.len()).filter(|&i| !done[i] && self.deps(i).iter().all(|&d| done[d])).collect()
    }
    fn seeds(&self) -> (Vec<usize>, Vec<bool>) {
        let done: Vec<bool> = self.ops.iter().map(|o| matches!(o, Op::Seed)).collect();
        ((0..done.len()).filter(|&i| done[i]).collect(), done)
    }
    pub fn random_order(&self, g: &mut Rng) -> Vec<usize> {
        let (mut o, mut done) = self.seeds();
        loop {
            let r = self.ready(&done);
            if r.is_empty() {
                return o;
            }
            let i = r[g.below(r.len())];
            done[i] = true;
            o.push(i)
        }
    }
    /// All orders of the queries that respect the dependencies, or None if there are more than max.
    pub fn all_orders(&self, max: usize) -> Option<Vec<Vec<usize>>> {
        fn go(s: &Script, o: &mut Vec<usize>, done: &mut Vec<bool>, out: &mut Vec<Vec<usize>>, max: usize) {
            if out.len() > max {
                return;
            }
            let r = s.ready(done);
            if r.is_empty() {
                out.push(o.clone())
            }
            for i in r {
                done[i] = true;
                o.push(i);
                go(s, o, done, out, max);
                o.pop();
                done[i] = false
            }
        }
        let ((mut o, mut done), mut out) = (self.seeds(), vec![]);
        go(self, &mut o, &mut done, &mut out, max);
        if out.len() > max {
            None
        } else {
            Some(out)
        }
    }
}

#[derive(Clone)]
pub enum Target {
    Real,
    Sym(Config),
    Six08(Options08),
    Six12,
    Ten09(Rule),
}
enum World {
    Real(u64),
    Ideal(Cipher, Box<dyn Simulator>),
}
/// What the distinguisher has seen.
struct View {
    r: usize,
    world: World,
    fs: Map<(usize, u8, W), W>,
    es: Map<(bool, u8, W, W), [W; 2]>,
    inputs: Vec<Vec<(u8, W)>>,
    plain: Vec<(u8, W, W)>,
    words: Vec<W>,
    queries: usize,
}
impl View {
    fn real(seed: u64, i: usize, k: u8, x: &W) -> W {
        Rng::at(seed, i as u64 * 256 + k as u64, &[x]).word()
    }
    fn f(&mut self, i: usize, k: u8, x: W) -> W {
        if let Some(&y) = self.fs.get(&(i, k, x)) {
            return y;
        }
        if names::on() {
            println!("  query F{}({})", i, names::show(x))
        }
        let y = match &mut self.world {
            World::Real(s) => Self::real(*s, i, k, &x),
            World::Ideal(e, s) => s.query(e, i, k, x),
        };
        self.fs.insert((i, k, x), y);
        self.inputs[i].push((k, x));
        self.words.extend([x, y]);
        self.queries += 1;
        y
    }
    fn e(&mut self, fwd: bool, k: u8, a: W, b: W) -> [W; 2] {
        if let Some(&y) = self.es.get(&(fwd, k, a, b)) {
            return y;
        }
        if names::on() {
            println!("  query E{}({}, {})", if fwd { "" } else { "^-1" }, names::show(a), names::show(b))
        }
        let y = match &mut self.world {
            World::Ideal(e, _) => e.query(fwd, k, [a, b]),
            World::Real(s) => {
                let mut t = [a, b];
                if fwd {
                    for i in 1..=self.r {
                        t = [t[1], t[0] ^ Self::real(*s, i, k, &t[1])]
                    }
                } else {
                    for i in (1..=self.r).rev() {
                        t = [t[1] ^ Self::real(*s, i, k, &t[0]), t[0]]
                    }
                }
                t
            }
        };
        self.es.insert((fwd, k, a, b), y);
        self.es.insert((!fwd, k, y[0], y[1]), [a, b]);
        self.plain.push(if fwd { (k, a, b) } else { (k, y[0], y[1]) });
        self.words.extend([a, b, y[0], y[1]]);
        self.queries += 1;
        y
    }
    fn failed(&self) -> Option<&'static str> {
        match &self.world {
            World::Ideal(_, s) => s.failure(),
            _ => None,
        }
    }
    /// Whether the view already contains the complete chain of a vertex.
    fn finished(&self, i: usize, k: u8, a: W, b: W) -> bool {
        let mut s = (i, a, b);
        for _ in 0..=self.r {
            s = if s.0 == self.r {
                match self.es.get(&(false, k, s.1, s.2)) {
                    Some(y) => (0, y[0], y[1]),
                    None => return false,
                }
            } else {
                match self.fs.get(&(s.0 + 1, k, s.2)) {
                    Some(&y) => (s.0 + 1, s.2, s.1 ^ y),
                    None => return false,
                }
            };
        }
        s == (i, a, b)
    }
    /// Follows all r + 1 edges of the chains of the given vertices; true if every chain is complete.
    /// mode 0: forward, chain by chain; 1: backward; 2: all steps in random order and direction.
    fn close(&mut self, vertices: Vec<(usize, u8, W, W)>, mode: u8, g: &mut Rng) -> bool {
        let r = self.r;
        let mut todo: Vec<_> = vertices.into_iter().rev().map(|s| (s, s, r + 1)).collect();
        let mut ok = true;
        while !todo.is_empty() {
            if matches!(self.failed(), Some(s) if s != "overwrite") {
                return false;
            }
            let j = if mode == 2 { g.below(todo.len()) } else { todo.len() - 1 };
            if mode == 0 || (mode == 2 && g.chance(1, 2)) {
                let (i, k, a, b) = todo[j].1;
                todo[j].1 = if i == r {
                    let y = self.e(false, k, a, b);
                    (0, k, y[0], y[1])
                } else {
                    (i + 1, k, b, a ^ self.f(i + 1, k, b))
                };
            } else {
                let (i, k, a, b) = todo[j].0;
                todo[j].0 = if i == 0 {
                    let y = self.e(true, k, a, b);
                    (r, k, y[0], y[1])
                } else {
                    (i - 1, k, b ^ self.f(i, k, a), a)
                };
            }
            todo[j].2 -= 1;
            if todo[j].2 == 0 {
                ok &= todo[j].0 == todo[j].1;
                todo.remove(j);
            }
        }
        ok
    }
}
/// For each word in turn: 0 if it is independent of the earlier words, otherwise a hash of its
/// expression in the earlier independent words.  Two sequences have the same linear relations
/// iff these expressions agree.
fn signature(words: &[W]) -> (Vec<u64>, usize) {
    let mut rows: Vec<Option<(W, W)>> = vec![None; 64 * L];
    let (mut out, mut rank) = (vec![], 0);
    for &w in words {
        let (mut v, mut c) = (w, W::ZERO);
        loop {
            let Some(i) = v.0.iter().position(|&x| x != 0) else {
                out.push(Rng::at(1, 1, &[&c]).next() | 1);
                break;
            };
            let p = 64 * i + v.0[i].trailing_zeros() as usize;
            match &rows[p] {
                Some((a, b)) => {
                    v = v ^ *a;
                    c = c ^ *b
                }
                None => {
                    c.0[rank / 64] ^= 1 << (rank % 64);
                    rank += 1;
                    rows[p] = Some((v, c));
                    out.push(0);
                    break;
                }
            }
        }
    }
    (out, rank)
}
#[derive(Clone, Copy)]
pub struct Finish {
    pub mode: u8,
    pub seed: u64,
    /** largest number of further chains or pairs that are evaluated in one phase */
    pub pairs: usize,
    pub trace: bool,
}
impl Finish {
    pub fn new(seed: u64) -> Finish {
        Finish { mode: [2, 0, 2, 1][seed as usize % 4], seed, pairs: usize::MAX, trace: false }
    }
}
pub struct Run {
    pub failure: Option<&'static str>,
    pub early: bool,
    pub consistent: bool,
    pub test: bool,
    pub sig: Vec<u64>,
    pub rank: usize,
    pub queries: usize,
    pub sizes: Vec<usize>,
    pub sizes_early: Vec<usize>,
    pub sim_queries: u64,
    pub sim_early: u64,
    pub stats: [u64; 10],
    pub words: Vec<W>,
}

pub fn run(s: &Script, order: &[usize], t: &Target, seed: u64, fin: Finish) -> Run {
    let r = s.r;
    let world = match t {
        Target::Real => World::Real(seed),
        Target::Sym(c) => World::Ideal(Cipher::new(seed, c.r, r), Box::new(Symbolic::new(c.clone(), seed + 1))),
        Target::Six08(o) => World::Ideal(Cipher::new(seed, r, r), Box::new(Six08::new(*o, seed + 1))),
        Target::Six12 => World::Ideal(Cipher::new(seed, r, r), Box::new(Six12::new(Rule::First, seed + 1))),
        Target::Ten09(o) => World::Ideal(Cipher::new(seed, r, r), Box::new(Ten09::new(*o, seed + 1))),
    };
    let mut v = View {
        r,
        world,
        fs: Map::default(),
        es: Map::default(),
        inputs: vec![vec![]; r + 1],
        plain: vec![],
        words: vec![],
        queries: 0,
    };
    let (mut val, mut known, mut g) =
        (vec![W::ZERO; 2 * s.ops.len()], vec![false; s.ops.len()], Rng::new(seed ^ 0x5eed));
    let ev = |val: &Vec<W>, x: &X| x.0.iter().fold(W::ZERO, |a, &w| a ^ val[w as usize]);
    for &i in order {
        match &s.ops[i] {
            Op::Seed => {
                val[2 * i] = g.word();
                v.words.push(val[2 * i])
            }
            Op::F(p, k, x) => val[2 * i] = v.f(*p, *k, ev(&val, x)),
            Op::E(d, k, a, b) => [val[2 * i], val[2 * i + 1]] = v.e(*d, *k, ev(&val, a), ev(&val, b)),
        }
        known[i] = true;
        if names::on() && v.failed().is_none() {
            for (n, x) in &s.names {
                if x.0.iter().any(|&w| w as usize / 2 == i) && x.0.iter().all(|&w| known[w as usize / 2]) {
                    names::give(n, ev(&val, x))
                }
            }
        }
    }
    let early = v.failed().is_some();
    let info = |v: &View| match &v.world {
        World::Ideal(e, s) => (s.sizes(), e.sim_queries, s.stats()),
        _ => (vec![], 0, [0; 10]),
    };
    let before = info(&v);
    if names::on() {
        if fin.trace {
            println!("  -- final evaluation --")
        } else {
            names::stop()
        }
    }
    let mut g = Rng::new(fin.seed);
    let mut first: Vec<_> = s.vertices.iter().map(|(i, k, a, b)| (*i, *k, ev(&val, a), ev(&val, b))).collect();
    first.extend(v.plain.iter().map(|&(k, a, b)| (0, k, a, b)));
    let mut consistent = v.close(first, fin.mode, &mut g);
    // then: unfinished chains with three consecutive known values (twice), pairs in rounds 3 and 4, and the former again
    for phase in 0..4 {
        if !consistent || v.failed().is_some() {
            break;
        }
        let mut more = vec![];
        for i in if phase == 2 { 3..4 } else { 1..r - 1 } {
            for &(k, a) in &v.inputs[i] {
                for &(l, b) in &v.inputs[i + 1] {
                    if k == l
                        && (phase == 2 || v.fs.contains_key(&(i + 2, k, a ^ v.fs[&(i + 1, k, b)])))
                        && !v.finished(i, k, a, b)
                    {
                        more.push((i, k, a, b))
                    }
                }
            }
        }
        if more.len() > fin.pairs {
            g.shuffle(&mut more);
            more.truncate(fin.pairs)
        }
        consistent &= v.close(more, fin.mode, &mut g);
    }
    let (sig, rank) = if L > 1 { signature(&v.words) } else { (vec![], 0) };
    let after = info(&v);
    Run {
        failure: v.failed(),
        early,
        consistent,
        test: s.test.as_ref().map_or(false, |x| ev(&val, x).is_zero()),
        sig,
        rank,
        queries: v.queries,
        sizes: after.0,
        sizes_early: before.0,
        sim_queries: after.1,
        sim_early: before.1,
        stats: after.2,
        words: v.words,
    }
}
/// Runs the script in the real and in the ideal world.  "pass" means that the test sees no difference.
pub fn compare(s: &Script, order: &[usize], t: &Target, seed: u64, fin: Finish) -> (&'static str, Run) {
    let quiet = names::pause();
    let real = run(s, order, &Target::Real, seed ^ 0xabcd, fin);
    names::resume(quiet);
    assert!(real.consistent);
    let mut t = t.clone();
    if let Target::Sym(c) = &mut t {
        c.q = real.queries as f64
    }
    let ideal = run(s, order, &t, seed, fin);
    let verdict = if ideal.failure == Some("overwrite") && !ideal.consistent {
        "overwrite, inconsistent with the cipher"
    } else if let Some(f) = ideal.failure {
        f
    } else if !ideal.consistent {
        "inconsistent with the cipher"
    } else if L > 1 && real.rank + 64 > 64 * L {
        "test limit: rank"
    } else if ideal.sig != real.sig {
        "linear relations differ"
    } else {
        "pass"
    };
    (verdict, ideal)
}
