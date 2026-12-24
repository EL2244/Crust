//! The search on one level. Rows are named by their places in the sorted order. A symbol is one byte, or two, over GF(256), where the points lie.
//! A walk over the places fixes the start of a pattern: a word P, and the values N of the polynomial that is zero at the places kept so far.
//! The allowed endings fill the bytes of registers, and their words are P + N Q. The walk and all addresses are public.
//! The walk and the lists of endings follow the natural order of the patterns, and of equal scores the first wins.
use super::*;
use core::ops::Range;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// The most places that an ending keeps.
const MOST: usize = 9;
pub(super) const ONES: u32 = 0x0101_0101;
#[cfg(test)]
thread_local! {
    /// The number of patterns scored for calls from this thread, and the sum of their squared scores.
    pub(crate) static TRIED: core::cell::Cell<(usize, u32)> = const { core::cell::Cell::new((0, 0)) };
    /// A digest of the scores in the order in which this thread met them.
    pub(crate) static ORDER: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}
macro_rules! each { ($i:ident in $($n:literal)*, $if:expr => $e:expr) => {$( let $i: usize = $n; if $if { $e } )*}; }
macro_rules! run {
    ($s:expr, $e:expr) => {
        $s.run(
            #[inline(always)]
            || $e,
        )
    };
}

fn byte(x: &[u32], i: usize) -> u32 {
    x[i / 4] >> (i % 4 * 8) & 255
}
/// The low byte of each lane, in all four.
#[inline(always)]
pub(super) fn fill<R: Reg>(r: R, x: R::R) -> R::R {
    let x = x | r.shl(x, 8);
    x | r.shl(x, 16)
}
/// Numbers c, c + 1, .. of 32 times the low byte of v and 32 times the next.
#[inline(always)]
fn halves<R: Reg>(r: R, v: u32, c: usize) -> R::R {
    r.sel(r.bit(r.iota(c), 3), r.all((v & 255) * ONES), r.all((v >> 8 & 255) * ONES))
}
/// Puts tables of 128 or 256 bytes in the form that `look` reads: the differences of entries 16 apart.
#[inline(always)]
pub(super) fn ready<R: Reg>(r: R, t: &mut [u32]) {
    for t in t.as_chunks_mut::<32>().0.iter_mut().filter(|_| r.bytes()) {
        (4..32).rev().for_each(|i| t[i] ^= t[i - 4]);
    }
}
/// In each byte, entry x mod 4 T of a table of 32, 128 or 256 bytes, which is read whole; x < 128 unless it has 256.
#[inline(always)]
pub(super) fn look<R: Reg, const T: usize>(r: R, t: &[u32; T], x: R::R) -> R::R {
    if R::WHOLE {
        entry(r, t, x)
    } else {
        apart(|| entry(r, t, x))
    }
}
/// Keeps portable code short.
#[inline(never)]
fn apart<T>(f: impl FnOnce() -> T) -> T {
    f()
}
#[inline(always)]
fn entry<R: Reg, const T: usize>(r: R, t: &[u32; T], x: R::R) -> R::R {
    #[inline(never)]
    fn scan<R: Reg>(r: R, t: &[u32], x: R::R) -> R::R {
        let (mut o, mut part) = (r.all(0), [r.all(0); 8]);
        for b in 0..4 {
            let (x, mut word) = (r.shr(x, 8 * b) & r.all(4 * t.len() as u32 - 1), r.all(0));
            for j in 0..8 {
                part[j] = r.same(r.shr(x, 2) & r.all(7), r.all(j as u32));
            }
            for (at, t) in t.as_chunks::<8>().0.iter().enumerate() {
                let mut v = r.all(0);
                for j in 0..8 {
                    v = r.xor_and(v, part[j], r.all(t[j]));
                }
                word = r.xor_and(word, v, r.same(r.shr(x, 5), r.all(at as u32)));
            }
            word = r.sel(r.bit(x, 1), word, r.shr(word, 16));
            o = o | r.shl(r.sel(r.bit(x, 0), word, r.shr(word, 8)) & r.all(255), 8 * b);
        }
        o
    }
    if !r.bytes() {
        return scan(r, t, x);
    } else if T == 8 {
        return r.by_sign8(r.shl(x, 3), r.shuffle(t, x), r.shuffle(&t[4..], x));
    }
    let mut parts = [x & r.all(127 * ONES); 8];
    for j in 1..8 {
        parts[j] = r.add8(parts[j - 1], r.all(240 * ONES));
    }
    if T == 32 {
        r.look128(t, &parts)
    } else {
        r.by_sign8(x, r.look128(t, &parts), r.look128(&t[32..], &parts))
    }
}
#[inline(always)]
fn twice<R: Reg>(r: R, a: R::R) -> R::R {
    r.add8(a, a) ^ r.by_sign8(a, r.all(0), r.all(27 * ONES))
}
/// Products in GF(256).
#[inline(always)]
pub(super) fn mul<R: Reg, const W: usize>(r: R, x: [R::R; W], by: R::R) -> [R::R; W] {
    if R::WHOLE {
        product(r, x, by)
    } else {
        apart(|| product(r, x, by))
    }
}
#[inline(always)]
fn product<R: Reg, const W: usize>(r: R, x: [R::R; W], mut by: R::R) -> [R::R; W] {
    let mut o = [r.all(0); W];
    for i in 0..8 {
        for w in 0..W {
            o[w] = o[w] ^ r.if_bit8(x[w], i, by);
        }
        by = twice(r, by);
    }
    o
}
/// A linear map of bytes: the images of the bytes of `unit`.
type Map = [u32; 8];
#[inline(always)]
fn unit<R: Reg>(r: R) -> [u32; 16] {
    from_fn(|i| if r.bytes() { (0x0302_0100 + i as u32 % 4 * 4 * ONES) << (i & 4) } else { ONES << (i % 8) })
}
/// From the images of 1, 2, 4, .., in the low bytes.
pub(super) fn linear<R: Reg>(r: R, images: impl Fn(usize) -> u32, o: &mut [u32]) {
    for (i, x) in (0..8).map(|i| (i, images(i) & 255)) {
        o[..8].iter_mut().zip(unit(r)).for_each(|(o, u)| *o ^= (u >> i & ONES) * x);
    }
}
#[inline(always)]
fn map<R: Reg>(r: R, t: &Map, x: R::R) -> R::R {
    #[inline(never)]
    fn by_bits<R: Reg>(r: R, t: &Map, x: R::R) -> R::R {
        (0..8).fold(r.all(0), |o, i| o ^ r.if_bit8(x, i, r.all(t[i])))
    }
    if r.bytes() {
        r.shuffle(t, x & r.all(15 * ONES)) ^ r.shuffle(&t[4..], r.shr(x, 4) & r.all(15 * ONES))
    } else {
        by_bits(r, t, x)
    }
}
/// Adds bytes to the sum of all, with carries, and to that of the odd ones.
#[inline(always)]
fn add<R: Reg>(r: R, [all, odd]: [R::R; 2], x: R::R) -> [R::R; 2] {
    [r.add(all, x), r.add(odd, r.odd8(x))]
}
/// Adds the distances of the slots a + b y.
#[inline(always)]
fn columns<R: Reg>(r: R, row: &Row, cols: usize, [a, b]: [R::R; 2], mut sum: [R::R; 2]) -> [R::R; 2] {
    let two = twice(r, b);
    let four = a ^ twice(r, two);
    let at = [a ^ b, a ^ two, r.xor3(a, b, two), four, four ^ b, four ^ two];
    each!(c in 0 1 2 3 4 5, c < cols => sum = add(r, sum, look(r, &row[TABLE + c], at[c])));
    sum
}
/// Replaces multiples of lower symbols by their scores.
#[inline(always)]
pub(super) fn score<R: Reg>(r: R, row: &Row, cols: usize, x: &mut [u32]) {
    let (n, odd, low) = (R::N, r.all(0xff00_ff00), r.all(0xffff));
    for o in x.chunks_exact_mut(4 * n) {
        let (u, v) = (r.ld(o, 0) | r.shl(r.ld(o, 2 * n), 16), r.ld(o, n) | r.shl(r.ld(o, 3 * n), 16));
        let [all, odd] = columns(r, row, cols, [r.sel(odd, u, r.shl(v, 8)), r.sel(odd, r.shr(u, 8), v)], [r.all(0); 2]);
        let even = r.sub(all, r.shl(odd, 8));
        each!(j in 0 1 2 3, true => r.st(o, j * n, [even & low, odd & low, r.shr(even, 16), r.shr(odd, 16)][j]));
    }
}

/// The allowed endings from place p on, which keep a places. After "erased" and after an index of length 0, 1, .. come the nodes `next`, where 0 is none.
#[derive(Clone, Copy, Default)]
struct Node {
    p: usize,
    a: usize,
    next: [usize; 10],
    count: usize,
    /// A guess at the time, and whether the endings go into registers, which start at `at` in `bytes` and `sets`.
    cost: u64,
    leaf: bool,
    at: Option<[usize; 2]>,
}
#[derive(Default)]
struct Plan {
    /// The last one is the root.
    nodes: Vec<Node>,
    /// For each kept place of the endings in a register: the place plus 32 times the index mod 4, then the indices if some are over 3.
    bytes: Vec<u8>,
    /// For each register the a sets of places with such indices, then the places that some of its endings erase or change.
    sets: Vec<u32>,
}
/// The indices with a length.
fn indices(len: usize) -> Range<usize> {
    1 << len >> 1..1 << len
}
/// Rows, columns to read, lanes, and the costs of a look-up, a map, a product and a node.
type Sizes = [usize; 7];
impl Plan {
    /// Plans are public and are made once.
    fn of(l: &Level, z: Sizes) -> Arc<Plan> {
        type Name = (Sizes, [usize; 4], &'static [&'static [u8]]);
        static MADE: Mutex<BTreeMap<Name, Arc<Plan>>> = Mutex::new(BTreeMap::new());
        // never waits, since a forked child may find the lock held
        let name = (z, [l.h, l.k, l.eta, l.longest], l.budget);
        MADE.try_lock().ok().and_then(|x| x.get(&name).cloned()).unwrap_or_else(|| {
            let mut made = Plan { nodes: vec![Node::default(), Node { p: z[0], count: 1, ..Node::default() }], ..Plan::default() };
            let root = made.node(l, z, [0, l.k, 0, 0, 0, 2 * l.k], &mut Default::default());
            made.lay(z, root);
            let made = Arc::new(made);
            let _ = MADE.try_lock().map(|mut x| x.insert(name, made.clone()));
            made
        })
    }
    /// The node for p and a. So far n indices are not zero, with the sum and the greatest of their lengths; x counts each place still to keep as 2.
    #[allow(clippy::type_complexity)]
    fn node(&mut self, l: &Level, z: Sizes, at: [usize; 6], seen: &mut (BTreeMap<u64, usize>, BTreeMap<[usize; 10], usize>)) -> usize {
        let ([p, a, n, sum, top, x], [rows, cols, lanes, look, map, mul, walk]) = (at, z);
        // with m more indices; x may fall further if fewer than two places are altered
        let early = 2usize.saturating_sub(p + a + n - l.k);
        let fits = |(m, c): (usize, &&[u8])| {
            c.iter().take(x - 2 * m + 1).skip(x - 2 * m - early * (a - m)).any(|c| sum + m + l.eta * top <= *c as usize)
        };
        if p + a > rows || n > 0 && !l.budget[n - 1..].iter().enumerate().take(a + 1).any(fits) {
            return 0;
        } else if a == 0 {
            return 1;
        }
        let at = at.iter().fold(0, |o, x| o << 8 | *x as u64);
        if let Some(i) = seen.0.get(&at) {
            return *i;
        }
        let mut o = Node { p, a, cost: walk as u64, ..Node::default() };
        o.next[0] = self.node(l, z, [p + 1, a, n, sum, top, x], seen);
        o.next[1] = self.node(l, z, [p + 1, a - 1, n, sum, top, x - early], seen);
        for len in 1..=l.longest {
            o.next[len + 1] = self.node(l, z, [p + 1, a - 1, n + 1, sum + len, top.max(len), x - 2], seen);
            if o.next[len + 1] == 0 {
                break;
            }
        }
        for (i, x) in o.next.iter().enumerate() {
            let (x, m) = (&self.nodes[*x], 1 << i.saturating_sub(2));
            (o.count, o.cost) = (o.count + m * x.count, o.cost + m as u64 * x.cost);
        }
        let (w, mut name) = (l.h / 8, o.next);
        let cost = o.count.div_ceil(lanes) as u64
            * ((rows - l.k + a) * (cols * look + w * (a + 2 * w - 2) * map) + (w + 1) * a * a * mul + 25) as u64
            + 5 * walk as u64;
        // long lists take time to make, and the number of a register is a byte
        if a == 1 || a <= MOST && o.count <= 256 * lanes && cost * (4 + (o.count > 1024) as u64) <= o.cost * 4 {
            (o.leaf, o.cost) = (true, cost);
        }
        name[0] = 32 * name[0] + p;
        let i = if o.count == 0 { 0 } else { *seen.1.entry(name).or_insert(self.nodes.len()) };
        self.nodes.resize(self.nodes.len().max(i + 1), o);
        seen.0.insert(at, i);
        i
    }
    /// The places and indices of all endings.
    fn list(&self, i: usize, mut now: Ending, j: usize, all: &mut Vec<Ending>) {
        let x = &self.nodes[i];
        for (at, &next) in x.next.iter().enumerate().filter(|x| *x.1 > 0) {
            for c in indices(at.max(1) - 1) {
                now[j] = [x.p as u8, c as u8];
                if next == 1 {
                    all.push(now)
                } else {
                    self.list(next, now, j + at.min(1), all)
                }
            }
        }
    }
    fn lay(&mut self, z: Sizes, i: usize) {
        let (x, mut all) = (self.nodes[i], vec![]);
        if i == 0 || x.at.is_some() {
            return;
        }
        self.nodes[i].at = Some([self.bytes.len(), self.sets.len()]);
        if !x.leaf {
            return x.next.iter().for_each(|i| self.lay(z, *i));
        }
        self.list(i, Ending::default(), 0, &mut all);
        assert!(x.count <= 256 * z[2]);
        // the last ending fills up
        all.resize(x.count.next_multiple_of(z[2]), all[x.count - 1]);
        for some in all.chunks(z[2]) {
            for j in 0..x.a {
                let far = some.iter().fold(0, |o, e| o | ((e[j][1] > 3) as u32) << e[j][0]);
                self.bytes.extend(some.iter().map(|e| e[j][0] | e[j][1] % 4 * 32));
                self.bytes.extend(some.iter().map(|e| e[j][1]).take(z[2] * (far > 0) as usize));
                self.sets.push(far);
            }
            let still = |e: &Ending| e[..x.a].iter().fold(0, |o, [p, c]| o | ((*c == 0) as u32) << p);
            self.sets.push(some.iter().fold(0, |o, e| o | !still(e)) & ((1 << z[0]) - (1 << x.p)));
        }
    }
}
type Ending = [[u8; 2]; MOST];
/// The members of a set.
#[inline(always)]
fn members(set: u32) -> impl Iterator<Item = usize> {
    core::iter::successors(Some(set), |x| Some(x & x.wrapping_sub(1))).take_while(|x| *x > 0).map(|x| x.trailing_zeros() as usize % 32)
}

/// 32 bytes for the places, twice.
type Line = [[u32; 8]; 2];
/// P, N, the inverses of N, and N over its value at the next place. Only P needs both halves if a register has 32 bytes.
type State = [Line; 4];
/// The least score in all halves of numbers, and for the node that gave it P, N, a, the scores of the even and of the odd lanes, and in each lane the coefficients of Q and the number of the register.
type Best = [[u32; 16]; FROM + 1];
const FROM: usize = 6 + 2 * MOST;
struct Walk<'a, S> {
    s: S,
    plan: &'a Plan,
    z: Sizes,
    /// Whether indices are under 128.
    short: bool,
    rows: &'a [Row],
    /// The points, the inverses of the numbers under 32, and the symbols of the first four indices.
    points: &'a Line,
    over: Map,
    near: &'a [[u32; 32]],
    /// The cost so far, and the part that is done here.
    at: u64,
    part: Range<u64>,
    best: &'a mut Best,
    /// Each byte of P and N four times, and the products with N as maps.
    wide: &'a mut [[u32; 32]; 3],
    by: &'a mut [Map; 32],
}
impl<S: Lanes> Walk<'_, S> {
    /// Whether the node has work in this part; else it is passed over.
    fn here(&mut self, i: usize) -> bool {
        let x = &self.plan.nodes[i];
        let here = i > 0 && self.at < self.part.end && self.part.start < self.at + if x.leaf { 1 } else { x.cost };
        self.at += if here && !x.leaf { self.z[6] as u64 } else { x.cost };
        here
    }
    /// `base` is the sum of the scores of the symbols kept so far and of all other first symbols.
    fn walk<const W: usize>(&mut self, i: usize, states: &mut [State], gone: u32, base: u32) {
        let (x, r, n) = (&self.plan.nodes[i], self.s.reg(), S::Reg::N);
        if x.leaf {
            return self.leaf::<W>(x, &states[0], gone, base);
        }
        if self.here(x.next[0]) {
            self.walk::<W>(x.next[0], states, gone | 1 << x.p, base);
        }
        let ([word, zero, over, unit], rest) = states.split_first_mut().unwrap();
        let (row, now) = (&self.rows[x.p], byte(&word[0], x.p) | byte(&word[1], x.p) << 8);
        run!(self.s, {
            let (d, v) = (r.ld(self.points.as_flattened(), 0) ^ r.all(row[0][POINT].wrapping_mul(ONES)), r.ld(zero.as_flattened(), 0));
            let [a, b] = mul(r, [d, r.all(byte(&over[0], x.p) * ONES)], v);
            r.st(rest[0][1].as_flattened_mut(), 0, a);
            r.st(unit.as_flattened_mut(), 0, b);
            r.st(rest[0][2].as_flattened_mut(), 0, mul(r, [r.ld(over.as_flattened(), 0)], look(r, &self.over, d))[0]);
        });
        for (len, &next) in x.next[1..].iter().enumerate().filter(|x| *x.1 > 0) {
            for y in &row[LIST..].as_flattened()[indices(len)] {
                if self.here(next) {
                    run!(self.s, {
                        let more = mul(r, [halves(r, now ^ y, 0), halves(r, now ^ y, 8)], r.ld(unit.as_flattened(), 0));
                        each!(w in 0 1, w * n < 8 * W => r.st(rest[0][0].as_flattened_mut(), 8 * w, r.ld(word.as_flattened(), 8 * w) ^ more[w]));
                    });
                    self.walk::<W>(next, rest, gone, base.wrapping_add(y >> 16));
                }
            }
        }
    }
    /// A is a, or MOST.
    #[inline(never)]
    fn leaf<const W: usize>(&mut self, x: &Node, [word, zero, over, _]: &State, gone: u32, base: u32) {
        run!(self.s, {
            let (r, n, [at, sets], a) = (self.s.reg(), S::Reg::N, x.at.unwrap(), x.a.clamp(1, MOST));
            for c in (0..self.rows.len()).step_by(n) {
                each!(u in 0 1 2, u != 1 || W == 2 => r.st(&mut self.wide[u], c, look(r, [&word[0], &word[1], &zero[0]][u], fill(r, r.iota(c)))));
            }
            // with 16 lanes, the maps of two places
            let (all, even) = (gone | ((1 << self.rows.len()) - (1 << x.p)), if n == 16 { 0x5555_5555 } else { !0 });
            for j in members((all | (all & !even) >> 1) & even) {
                let v = r.sel(r.bit(r.iota(0), 3), r.all(self.wide[2][j]), r.all(self.wide[2][j | 1]));
                r.st(self.by.as_flattened_mut(), 8 * j, mul(r, [v], r.ld(&unit(r), 0))[0]);
            }
            let (mut bytes, mut least) = (self.plan.bytes[at..].chunks_exact(4 * n), [r.ld(&self.best[0], 0); 2]);
            let (mut q, mut at) = ([[r.all(0); W]; MOST], [r.all(0); MOST]);
            for i in 0..x.count.div_ceil(4 * n) {
                let sets = &self.plan.sets[sets + i * (a + 1)..][..a + 1];
                for j in 0..a {
                    let (p, mut y) = (r.ld8(bytes.next().unwrap(), 0), [r.all(0); W]);
                    for w in 0..W {
                        y[w] = look(r, &self.near[w], p);
                    }
                    if sets[j] > 0 {
                        let index = r.ld8(bytes.next().unwrap(), 0);
                        for i in members(sets[j]) {
                            let other = r.add(p & r.all(31 * ONES) ^ r.all(i as u32 * ONES), r.all(127 * ONES));
                            for (y, t) in y.iter_mut().zip(&self.rows[i][PLANES..]) {
                                *y = r.by_sign8(
                                    other,
                                    if self.short { look::<_, 32>(r, t.first_chunk().unwrap(), index) } else { look(r, t, index) },
                                    *y,
                                );
                            }
                        }
                    }
                    for w in 0..W {
                        y[w] = y[w] ^ look(r, &word[w], p);
                    }
                    (q[j], at[j]) = (mul(r, y, look(r, &over[0], p)), look(r, &self.points[0], p));
                }
                // Newton's form, then coefficients
                for d in 0..a - 1 {
                    for j in d + 1..a {
                        for w in 0..W {
                            q[j][w] = q[j][w] ^ q[d][w];
                        }
                        q[j] = mul(r, q[j], look(r, &self.over, at[j] ^ at[d]));
                    }
                }
                for d in (0..a - 1).rev() {
                    for j in d + 1..a {
                        let more = mul(r, q[j], at[d]);
                        for w in 0..W {
                            q[j - 1][w] = q[j - 1][w] ^ more[w];
                        }
                    }
                }
                let (mut sum, mut rest) = ([r.all(0); 2], base);
                for j in members(gone | sets[a]) {
                    let (row, mut y) = (&self.rows[j], q[a - 1]);
                    let m = &row[0].as_chunks().0[1..];
                    rest = rest.wrapping_sub(row[0][SCORE]);
                    for q in q[..a - 1].iter().rev() {
                        for w in 0..W {
                            y[w] = map(r, &m[0], y[w]) ^ q[w];
                        }
                    }
                    for w in 0..W {
                        y[w] = r.all(self.wide[w][j]) ^ map(r, &self.by[j], y[w]);
                    }
                    sum = match y[..] {
                        [a, b] => {
                            columns(r, row, self.z[1], [map(r, &m[1], a) ^ map(r, &m[2], b), map(r, &m[3], a) ^ map(r, &m[4], b)], sum)
                        }
                        _ => add(r, sum, look(r, &row[TABLE], y[0])),
                    };
                }
                let (rest, top) = (r.all(rest | rest << 16), r.all(0x8000_8000));
                let sum = [r.add(r.sub(sum[0], r.shl(sum[1], 8)), rest), r.add(sum[1], rest)];
                #[cfg(test)]
                {
                    let mut t = [[0; 16]; 2];
                    each!(j in 0 1, true => r.st(&mut t[j], 0, sum[j]));
                    assert!((x.count - 4 * n * i..4 * n).all(|j| lane(&t, j) == lane(&t, j - 1)), "lanes that fill up repeat an ending");
                    TRIED.set(
                        (0..4 * n)
                            .take(x.count - 4 * n * i)
                            .map(|i| lane(&t, i))
                            .fold(TRIED.get(), |t, x| (t.0 + 1, t.1.wrapping_add(x * x))),
                    );
                    ORDER.set((0..4 * n).take(x.count - 4 * n * i).fold(ORDER.get(), |o, i| o.wrapping_mul(31).wrapping_add(lane(&t, i))));
                }
                let old = r.sel(r.all(0xff00_ff00), r.shr(r.sub(sum[0] | top, least[0]), 8), r.sub(sum[1] | top, least[1]));
                least = [r.min16(least[0], sum[0]), r.min16(least[1], sum[1])];
                for (q, o) in q[..a].iter().zip(self.best[6..].as_chunks_mut::<2>().0) {
                    for w in 0..W {
                        let kept = r.by_sign8(old, q[w], r.ld(&o[w], 0));
                        r.st(&mut o[w], 0, kept);
                    }
                }
                let from = r.by_sign8(old, r.all(i as u32 * ONES), r.ld(&self.best[FROM], 0));
                r.st(&mut self.best[FROM], 0, from);
            }
            let mut v = r.min16(least[0], least[1]);
            for j in 0..n.ilog2() {
                v = r.min16(v, r.turn(v, 1 << j));
            }
            v = r.min16(v, r.shr(v, 16) | r.shl(v, 16));
            let less = r.neg(r.sub(v, r.ld(&self.best[0], 0)));
            macro_rules! take { ($($i:literal $c:expr, $x:expr;)*) => {$( let x = r.sel(less, r.ld(&self.best[$i], $c), $x); r.st(&mut self.best[$i], $c, x); )*}; }
            take!(0 0, v; 1 0, r.ld(word.as_flattened(), 0); 1 16 - n, r.ld(word.as_flattened(), 16 - n); 2 0, r.ld(zero.as_flattened(), 0); 3 0, r.all(a as u32); 4 0, least[0]; 5 0, least[1];);
        })
    }
}
/// The score of byte i.
fn lane(sums: &[[u32; 16]], i: usize) -> u32 {
    sums[i % 2][i / 4] >> (i / 2 % 2 * 16) & 0xffff
}

/// `word` gets the symbols of the first word with the least score, by row.
pub(super) fn search<S: Lanes, const W: usize>(
    s: S,
    p: &MessageCode,
    mem: Memory,
    threads: usize,
    rows: &[Row],
    word: &mut [u32],
) -> Result<(), Error> {
    let (r, n, l) = (s.reg(), S::Reg::N, [&p.upper, &p.lower][W - 1]);
    let [look, map, product, walk] = if r.bytes() { [15, 3, 10, 100] } else { [200, 15, 15, 300] };
    let z = [p.rows, [1, p.cols][W - 1], 4 * n, look, map, product, walk];
    let (plan, size, of) = (&*Plan::of(l, z), 352 + 64 * l.k, 4 * threads - 3);
    let mut room = scratch::<u32>(96 + threads * size + of * size_of::<Best>() / 4, mem)?;
    let (shared, room) = room.split_at_mut(96);
    let (room, best) = room.split_at_mut(threads * size);
    let best: &mut [Best] = best.as_chunks_mut().0.as_chunks_mut().0;
    let (near, more) = shared.split_at_mut(64);
    let ((points, coefficients), mut base) = (more.split_at_mut(16), 0u32);
    for (i, row) in rows.iter().enumerate() {
        let put = |o: &mut [u32], x: u32| o[i / 4] |= (x & 255) << (i % 4 * 8);
        (0..8).for_each(|j| put(&mut near[8 * j..], row[LIST][j % 4] >> (j / 4 * 8)));
        (0..2).for_each(|j| put(&mut points[8 * j..], row[0][POINT]));
        base = base.wrapping_add(row[0][SCORE]);
    }
    ready(r, near);
    let (points, over, root) = (
        points.as_chunks().0.first_chunk().unwrap(),
        from_fn(|i| (0..4).map(|j| p.upper.over[4 * i + j] << (8 * j)).sum()),
        plan.nodes.len() - 1,
    );
    #[cfg(test)]
    let tried = Mutex::new(vec![]);
    share(&mut room.chunks_exact_mut(size).collect::<Vec<_>>(), best.iter_mut().zip(0..), |room, (best, part)| {
        let ((wide, room), each) = (room.split_at_mut(96), plan.nodes[root].cost / of as u64 + 1);
        let (by, states) = room.split_at_mut(256);
        best[0].fill(0x7fff_7fff);
        states[16..48].fill(ONES);
        let (wide, by) = (wide.as_chunks_mut().0.try_into().unwrap(), by.as_chunks_mut().0.try_into().unwrap());
        let mut w = Walk {
            s,
            plan,
            z,
            short: l.longest < 8,
            rows,
            points,
            over,
            near: near.as_chunks().0,
            at: 0,
            part: part * each..(part + 1) * each,
            best,
            wide,
            by,
        };
        if w.here(root) {
            w.walk::<W>(root, states.as_chunks_mut().0.as_chunks_mut().0.as_chunks_mut().0, 0, base);
        }
        #[cfg(test)]
        tried.lock().unwrap().push(TRIED.take());
    });
    #[cfg(test)]
    TRIED.set(tried.lock().unwrap().iter().fold(TRIED.get(), |a, b| (a.0 + b.0, a.1.wrapping_add(b.1))));
    let (best, others) = best.split_first_mut().unwrap();
    for other in others {
        let less = s.neg(other[0][0].wrapping_sub(best[0][0]));
        best.as_flattened_mut().iter_mut().zip(other.as_flattened()).for_each(|(o, x)| *o ^= (*o ^ x) & less);
    }
    // the least score, then the first register, then the first lane; the hidden zero as in `same`
    let mut first = !0 >> 1 ^ s.neg(0);
    for i in 0..4 * n {
        let now = lane(&best[4..], i) << 8 | byte(&best[FROM], i);
        let won = s.neg(now.wrapping_sub(first));
        first ^= (first ^ now) & won;
        coefficients.iter_mut().zip(best[6..FROM].as_chunks().0).for_each(|(o, [a, b])| *o ^= (*o ^ byte(a, i) ^ byte(b, i) << 8) & won);
    }
    run!(
        s,
        for c in (0..16).step_by(n) {
            let mut y = r.all(0);
            for j in (0..MOST).rev() {
                y = mul(r, [y], r.ld(points.as_flattened(), 0))[0]
                    ^ halves(r, coefficients[j] & s.neg((j as u32).wrapping_sub(best[3][0])), c);
            }
            y = mul(r, [y], r.ld(&best[2], 0))[0] ^ r.ld(&best[1], c);
            r.st(&mut best[1], c, y);
        }
    );
    for (i, o) in word[..rows.len()].iter_mut().enumerate() {
        let y = rows
            .iter()
            .enumerate()
            .fold(0, |y, (j, row)| y | (byte(&best[1], j) | byte(&best[1], 32 + j) << 8) & same(s, row[0][POINT], i));
        *o = (0..l.h).fold(0, |o, b| o ^ l.basis[b] & s.neg(y << (31 - b)));
    }
    Ok(())
}
