//! Earlier simulators (one key): six rounds (2008), six rounds for sequential distinguishers (2012), ten rounds (2009).
use crate::cipher::*;
use crate::names;
use crate::symbolic::Rule;
use crate::word::*;
use std::collections::VecDeque;

struct Tables {
    list: Vec<Vec<W>>,
    map: Vec<Map<W, W>>,
    rng: Rng,
    order: Rule,
    shuffle: Rng,
    overwrote: bool,
}
impl Tables {
    fn new(r: usize, order: Rule, seed: u64) -> Tables {
        Tables {
            list: vec![vec![]; r + 1],
            map: (0..=r).map(|_| Map::default()).collect(),
            rng: Rng::new(seed),
            order,
            shuffle: Rng::new(!seed),
            overwrote: false,
        }
    }
    fn has(&self, i: usize, x: W) -> bool {
        self.map[i].contains_key(&x)
    }
    fn get(&self, i: usize, x: W) -> W {
        self.map[i][&x]
    }
    fn set(&mut self, i: usize, x: W, y: W) {
        if names::on() {
            println!(
                "      F{}({}) := {}{}",
                i,
                names::show(x),
                names::show(y),
                if self.has(i, x) { "   OVERWRITE" } else { "" }
            )
        }
        if self.map[i].insert(x, y).is_some() {
            self.overwrote = true
        } else {
            self.list[i].push(x)
        }
    }
    fn draw(&mut self, i: usize, x: W) {
        let y = self.rng.word();
        self.set(i, x, y)
    }
    fn all(&self, i: usize) -> Vec<W> {
        self.list[i].clone()
    }
    /// The order of a "for all" loop.
    fn arrange<T>(&mut self, mut v: Vec<T>) -> Vec<T> {
        match self.order {
            Rule::First => {}
            Rule::Last => v.reverse(),
            Rule::Random => self.shuffle.shuffle(&mut v),
        }
        v
    }
    fn sizes(&self) -> Vec<usize> {
        self.list.iter().map(|l| l.len()).collect()
    }
}

#[derive(Clone, Copy)]
pub struct Options08 {
    pub order: Rule,
    /// skip a 3-chain that has been completed before (implicit in the published pseudocode)
    pub skip_completed: bool,
    pub virtual_chains: bool,
    pub xor1: bool,
    pub xor2: bool,
    pub xor3: bool,
    /// in XorQuery2: 0 = rounds 3 and 4 as printed, 1 = exchanged, 2 = both
    pub xor2_rounds: u8,
    pub bmax: usize,
}
impl Options08 {
    pub fn full(order: Rule) -> Options08 {
        Options08 {
            order,
            skip_completed: true,
            virtual_chains: true,
            xor1: true,
            xor2: true,
            xor3: true,
            xor2_rounds: 0,
            bmax: 400,
        }
    }
}
pub struct Six08 {
    o: Options08,
    t: Tables,
    done: Map<(W, W), ()>,
    fail: Option<&'static str>,
}
type R<T> = Result<T, &'static str>;
/// Round i, or its mirror image.
fn p(m: bool, i: usize) -> usize {
    if m {
        7 - i
    } else {
        i
    }
}
/// In the orientation m = false: P(l, r) = (s, t).  In the mirror image: P^-1, with the words exchanged.
fn down(e: &mut Cipher, m: bool, l: W, r: W) -> (W, W) {
    if m {
        let a = e.sim(false, 0, [r, l]);
        (a[1], a[0])
    } else {
        let a = e.sim(true, 0, [l, r]);
        (a[0], a[1])
    }
}
fn dedup<T: PartialEq>(v: Vec<T>) -> Vec<T> {
    let mut o = vec![];
    for x in v {
        if !o.contains(&x) {
            o.push(x)
        }
    }
    o
}

impl Six08 {
    pub fn new(o: Options08, seed: u64) -> Six08 {
        Six08 { o, t: Tables::new(6, o.order, seed), done: Map::default(), fail: None }
    }
    fn define(&mut self, e: &mut Cipher, i: usize, x: W) -> R<()> {
        if self.t.has(i, x) {
            return Ok(());
        } // defined meanwhile by a recursive call
        self.t.draw(i, x);
        self.chain_query(e, x, i)
    }
    /// The lines (F2,+), (F2,-), (F4,-), (F6,+) of the table, as j = 2, 1, 4, 6 in orientation m = false;
    /// the other four lines are their mirror images.  A chain is returned as its values in rounds (1,2) or (2,3).
    fn chains(&mut self, e: &mut Cipher, m: bool, line: usize, x: W) -> Vec<(W, W)> {
        let t = &self.t;
        let mut out = vec![];
        match line {
            2 => {
                for y in t.all(p(m, 3)) {
                    if t.has(p(m, 4), x ^ t.get(p(m, 3), y)) {
                        out.push((x, y))
                    }
                }
            }
            4 => {
                for y in t.all(p(m, 3)) {
                    let x2 = x ^ t.get(p(m, 3), y);
                    if t.has(p(m, 2), x2) {
                        out.push((x2, y))
                    }
                }
            }
            6 => {
                for r in t.all(p(m, 1)) {
                    for x2 in t.all(p(m, 2)) {
                        if down(e, m, x2 ^ t.get(p(m, 1), r), r).0 == x {
                            out.push((r, x2))
                        }
                    }
                }
            }
            _ => {
                let mut virt: Map<W, ()> = Map::default();
                if self.o.virtual_chains {
                    for r in t.all(p(m, 1)) {
                        for x2 in t.all(p(m, 2)) {
                            if x2 != x {
                                virt.insert(down(e, m, x2 ^ t.get(p(m, 1), r), r).0, ());
                            }
                        }
                    }
                }
                for r in t.all(p(m, 1)) {
                    let s = down(e, m, x ^ t.get(p(m, 1), r), r).0;
                    if t.has(p(m, 6), s) || virt.contains_key(&s) {
                        out.push((r, x))
                    }
                }
            }
        }
        self.t.arrange(out)
    }
    fn complete(&mut self, e: &mut Cipher, m: bool, line: usize, c: (W, W), u: &mut Vec<(W, usize)>) -> R<()> {
        let mut x = [W::ZERO; 8];
        let call = |t: &mut Tables, u: &mut Vec<(W, usize)>, i: usize, a: W| {
            if !t.has(p(m, i), a) {
                t.draw(p(m, i), a);
                u.push((a, p(m, i)))
            }
            t.get(p(m, i), a)
        };
        let inner = line == 2 || line == 4;
        if inner {
            (x[2], x[3]) = c;
            x[1] = x[3] ^ self.t.get(p(m, 2), x[2])
        } else {
            (x[1], x[2]) = c;
            x[3] = x[1] ^ self.t.get(p(m, 2), x[2])
        }
        x[0] = x[2] ^ call(&mut self.t, u, 1, x[1]);
        (x[6], x[7]) = down(e, m, x[0], x[1]);
        let id = if m { (x[7], x[6]) } else { (x[0], x[1]) };
        if self.o.skip_completed && self.done.contains_key(&id) {
            return Ok(());
        }
        let j = if inner {
            x[4] = x[2] ^ self.t.get(p(m, 3), x[3]);
            x[5] = x[3] ^ self.t.get(p(m, 4), x[4]);
            5
        } else {
            x[5] = x[7] ^ call(&mut self.t, u, 6, x[6]);
            x[4] = x[2] ^ call(&mut self.t, u, 3, x[3]);
            4
        };
        if names::on() {
            println!(
                "    CompleteChain, adapting F{}({}) and F{}({})",
                p(m, j),
                names::show(x[j]),
                p(m, j + 1),
                names::show(x[j + 1])
            )
        }

        if self.t.has(p(m, j), x[j]) || self.t.has(p(m, j + 1), x[j + 1]) {
            return Err("abort at step 9");
        }
        for i in if m { [j + 1, j] } else { [j, j + 1] } {
            self.t.set(p(m, i), x[i], x[i - 1] ^ x[i + 1]);
            u.push((x[i], p(m, i)))
        }
        self.done.insert(id, ());
        Ok(())
    }
    fn chain_query(&mut self, e: &mut Cipher, x: W, k: usize) -> R<()> {
        if self.t.list.iter().any(|l| l.len() >= self.o.bmax) {
            return Err("history bound");
        }
        if names::on() {
            println!("    ChainQuery({}, {})", names::show(x), k)
        }
        if self.o.xor1 && k != 3 && k != 4 {
            self.xor1(e, x, k)?
        }
        if self.o.xor2 && k != 2 && k != 5 {
            self.xor2(e, x, k)?
        }
        if self.o.xor3 && (k == 3 || k == 4) {
            self.xor3(e, x, k)?
        }
        let lines: &[(bool, usize)] = match k {
            1 => &[(true, 6)],
            2 => &[(false, 2), (false, 1)],
            3 => &[(true, 4)],
            4 => &[(false, 4)],
            5 => &[(true, 1), (true, 2)],
            _ => &[(false, 6)],
        };
        let mut u = vec![];
        for &(m, line) in lines {
            for c in self.chains(e, m, line, x) {
                self.complete(e, m, line, c, &mut u)?
            }
        }
        while !u.is_empty() {
            let j = match self.o.order {
                Rule::First => 0,
                Rule::Last => u.len() - 1,
                Rule::Random => self.t.shuffle.below(u.len()),
            };
            let (y, i) = u.remove(j);
            self.chain_query(e, y, i)?
        }
        Ok(())
    }
    /// Written for k = 2, 6; the cases k = 5, 1 are the mirror images.
    fn xor1(&mut self, e: &mut Cipher, x: W, k: usize) -> R<()> {
        let m = k == 5 || k == 1;
        let (f2, f6, mut set) = (self.t.all(p(m, 2)), self.t.all(p(m, 6)), vec![]);
        if p(m, k) == 2 {
            for (i, &a) in f6.iter().enumerate() {
                for &b in &f6[..i] {
                    set.push(x ^ a ^ b)
                }
            }
        } else {
            for &a in &f2 {
                for &b in &f6 {
                    set.push(a ^ x ^ b)
                }
            }
        }
        set.retain(|&y| !self.t.has(p(m, 2), y));
        let fires = |t: &Tables, e: &mut Cipher, y: W| {
            t.all(p(m, 1)).into_iter().any(|r| {
                let s = down(e, m, t.get(p(m, 1), r) ^ y, r).0;
                t.has(p(m, 6), s)
            })
        };
        if !set.iter().any(|&y| fires(&self.t, e, y)) {
            return Ok(());
        } // then the order of the loop does not matter
        for y in self.t.arrange(dedup(set)) {
            if fires(&self.t, e, y) {
                if names::on() {
                    println!("    XorQuery1 fires")
                }
                self.define(e, p(m, 2), y)?
            }
        }
        Ok(())
    }
    /// Steps 3-4 for m = false; steps 1-2 are the mirror image.
    fn xor2(&mut self, e: &mut Cipher, x: W, k: usize) -> R<()> {
        for m in [true, false] {
            let j = p(m, k);
            let mid = match self.o.xor2_rounds {
                0 => j == 4,
                1 => j == 3,
                _ => j == 3 || j == 4,
            };
            if j != 1 && !mid {
                continue;
            }
            let mut set = vec![];
            for r in self.t.all(p(m, 1)) {
                for x2 in self.t.all(p(m, 2)) {
                    let (s, t) = down(e, m, x2 ^ self.t.get(p(m, 1), r), r);
                    if !self.t.has(p(m, 6), s) {
                        set.push((s, t, self.t.get(p(m, 2), x2) ^ r))
                    }
                }
            }
            let fires = |tb: &Tables, e: &mut Cipher, (s, t, y): (W, W, W)| {
                if j == 1 {
                    tb.all(p(m, 3)).into_iter().any(|y2| y2 != y && down(e, !m, t ^ y ^ y2, s).0 == x)
                } else {
                    let r = down(e, !m, t ^ x ^ y, s).0;
                    tb.has(p(m, 1), r)
                }
            };
            if !set.iter().any(|&c| fires(&self.t, e, c)) {
                continue;
            }
            for (s, t, y) in self.t.arrange(set) {
                if fires(&self.t, e, (s, t, y)) {
                    if names::on() {
                        println!("    XorQuery2 fires")
                    }
                    self.define(e, p(m, 6), s)?
                }
            }
        }
        Ok(())
    }
    /// Steps 3-4 (k = 4); steps 1-2 (k = 3) are the mirror image.
    fn xor3(&mut self, e: &mut Cipher, x: W, k: usize) -> R<()> {
        let m = k == 3;
        let mut set = vec![];
        for r in self.t.all(p(m, 1)) {
            for x2 in self.t.all(p(m, 2)) {
                let y = r ^ self.t.get(p(m, 2), x2);
                if !self.t.has(p(m, 3), y) {
                    continue;
                }
                let z = x2 ^ self.t.get(p(m, 3), y);
                if !self.t.has(p(m, 4), z) {
                    set.push((z, down(e, m, x2 ^ self.t.get(p(m, 1), r), r).0))
                }
            }
        }
        let mut hit = vec![];
        for a in &set {
            for b in &set {
                if a.0 == b.0 && x == a.0 ^ a.1 ^ b.1 {
                    hit.push(a.0)
                }
            }
        }
        for z in self.t.arrange(dedup(hit)) {
            if names::on() {
                println!("    XorQuery3 fires")
            }
            self.define(e, p(m, 4), z)?
        }
        Ok(())
    }
}
impl Simulator for Six08 {
    fn query(&mut self, e: &mut Cipher, i: usize, _k: u8, x: W) -> W {
        if self.fail.is_none() {
            if let Err(s) = self.define(e, i, x) {
                if names::on() {
                    println!("    ABORT: {}", s)
                }
                self.fail = Some(s)
            }
        }
        if self.fail.is_some() {
            W::ZERO
        } else {
            self.t.get(i, x)
        }
    }
    fn failure(&self) -> Option<&'static str> {
        self.fail
    }
    fn stats(&self) -> [u64; 10] {
        [0; 10]
    }
    fn sizes(&self) -> Vec<usize> {
        self.t.sizes()
    }
}

/// Completes every pair of values in rounds 3 and 4 and nothing else.
pub struct Six12 {
    t: Tables,
}
impl Six12 {
    pub fn new(order: Rule, seed: u64) -> Six12 {
        Six12 { t: Tables::new(6, order, seed) }
    }
}
impl Simulator for Six12 {
    fn query(&mut self, e: &mut Cipher, i: usize, k: u8, x: W) -> W {
        if !self.t.has(i, x) {
            self.t.draw(i, x);
            if i == 3 || i == 4 {
                let m = i == 3;
                for y in self.t.all(p(m, 3)) {
                    let x2 = x ^ self.t.get(p(m, 3), y);
                    let r = y ^ self.query(e, p(m, 2), k, x2);
                    let l = x2 ^ self.query(e, p(m, 1), k, r);
                    let (s, t) = down(e, m, l, r);
                    let a = y ^ self.t.get(p(m, 4), x);
                    self.t.set(p(m, 5), a, x ^ s);
                    self.t.set(p(m, 6), s, a ^ t);
                }
            }
        }
        self.t.get(i, x)
    }
    fn failure(&self) -> Option<&'static str> {
        if self.t.overwrote {
            Some("overwrite")
        } else {
            None
        }
    }
    fn sizes(&self) -> Vec<usize> {
        self.t.sizes()
    }
}

pub struct Ten09 {
    t: Tables,
    queue: VecDeque<(W, W, usize, usize)>,
    done: Map<(W, W, usize), ()>,
}
impl Ten09 {
    pub fn new(order: Rule, seed: u64) -> Ten09 {
        Ten09 { t: Tables::new(10, order, seed), queue: VecDeque::new(), done: Map::default() }
    }
    fn inner(&mut self, e: &mut Cipher, i: usize, x: W) -> W {
        if !self.t.has(i, x) {
            self.t.draw(i, x);
            let (t, mut new) = (&self.t, vec![]);
            if i == 2 || i == 9 {
                let (l2, l9) = if i == 2 { (vec![x], t.all(9)) } else { (t.all(2), vec![x]) };
                for x1 in t.all(1) {
                    for &x2 in &l2 {
                        for &x9 in &l9 {
                            for x10 in t.all(10) {
                                if e.sim(true, 0, [x2 ^ t.get(1, x1), x1]) == [x10, x9 ^ t.get(10, x10)] {
                                    new.push((x1, x2, 1, if i == 2 { 3 } else { 7 }))
                                }
                            }
                        }
                    }
                }
            } else if i == 5 {
                for x6 in t.all(6) {
                    new.push((x, x6, 5, 3))
                }
            } else if i == 6 {
                for x5 in t.all(5) {
                    new.push((x5, x, 5, 7))
                }
            }
            let new = self.t.arrange(new);
            self.queue.extend(new);
        }
        self.t.get(i, x)
    }
    fn forward(&mut self, e: &mut Cipher, mut a: W, mut b: W, mut k: usize, l: usize) -> (W, W) {
        while k != l {
            if k == 10 {
                [a, b] = e.sim(false, 0, [a, b]);
                k = 0
            } else {
                (a, b) = (b, a ^ self.inner(e, k + 1, b));
                k += 1
            }
        }
        (a, b)
    }
    fn backward(&mut self, e: &mut Cipher, mut a: W, mut b: W, mut k: usize, l: usize) -> (W, W) {
        while k != l {
            if k == 0 {
                [a, b] = e.sim(true, 0, [a, b]);
                k = 10
            } else {
                (a, b) = (b ^ self.inner(e, k, a), a);
                k -= 1
            }
        }
        (a, b)
    }
}
impl Simulator for Ten09 {
    fn query(&mut self, e: &mut Cipher, i: usize, _k: u8, x: W) -> W {
        let y = self.inner(e, i, x);
        while let Some((a, b, k, l)) = self.queue.pop_front() {
            if self.done.contains_key(&(a, b, k)) {
                continue;
            }
            if names::on() {
                println!("    dequeue ({}, {}, {}, {})", names::show(a), names::show(b), k, l)
            }
            let (u, v) = self.forward(e, a, b, k, l - 1);
            let (w, z) = self.backward(e, a, b, k, l + 1);
            self.t.set(l, v, u ^ w);
            self.t.set(l + 1, w, v ^ z);
            let (x1, x2) = self.backward(e, a, b, k, 1);
            let (x5, x6) = self.forward(e, x1, x2, 1, 5);
            self.done.insert((x1, x2, 1), ());
            self.done.insert((x5, x6, 5), ());
        }
        y
    }
    fn failure(&self) -> Option<&'static str> {
        if self.t.overwrote {
            Some("overwrite")
        } else {
            None
        }
    }
    fn sizes(&self) -> Vec<usize> {
        self.t.sizes()
    }
}
