//! The message code: two Reed-Solomon words with wide symbols, one symbol of each in every row, which choose a slot in
//! each column of the row. The decoder sorts symbols and rows, and tries a fixed list of places in the sorted orders.
//! It does the same steps at the same addresses for all inputs.
use super::lanes::Lanes;
use super::reg::Reg;
use super::{scratch, share};
use crate::{Error, Memory};
use core::array::from_fn;

mod search;
mod slots;
use search::{fill, linear, look, mul, ready, search, ONES};
pub(crate) use slots::slot;
#[cfg(test)]
pub(crate) use {
    search::{ORDER, TRIED},
    slots::{room, upper_scores},
};

/// Bits of a slot.
pub(crate) const SLOT: usize = 8;
#[derive(Clone, Copy, Debug)]
pub(crate) struct Level {
    /// Bits of a symbol, and message symbols.
    pub(crate) h: usize,
    pub(crate) k: usize,
    /// The bound s0 on scores in the reliability of a row.
    pub(crate) sure: u32,
    /// The weight of the greatest length in the cost of a pattern, and the bound on lengths.
    pub(crate) eta: usize,
    pub(crate) longest: usize,
    /// C(n, x) is `budget[n - 1][x]`, or 0 outside the table.
    pub(crate) budget: &'static [&'static [u8]],
    /// The modulus, with its top bit.
    pub(crate) poly: u32,
    /// A basis, made of the powers of a root w of the upper modulus and their products with x, and the coordinates of the powers of x.
    basis: [u32; 16],
    dual: [u32; 16],
    /// The points of the rows, which are sums of powers of w, and their inverses; 1 for 0.
    points: [u32; 32],
    over: [u32; 32],
}
#[derive(Clone, Copy, Debug)]
pub(crate) struct MessageCode {
    /// Rows, and cells and columns in a row.
    pub(crate) rows: usize,
    pub(crate) per: usize,
    pub(crate) cols: usize,
    /// Upper scores are cut to [per / 8, clip].
    pub(crate) clip: u32,
    pub(crate) upper: Level,
    pub(crate) lower: Level,
}
impl Level {
    /// From the table of the message code in the paper.
    pub(crate) const fn new([h, k, sure, eta, longest]: [usize; 5], budget: &'static [&'static [u8]]) -> Level {
        assert!((h == 8 || h == 16) && 1 <= longest && longest <= 8 && 1 <= k && sure < 1024 && budget.len() <= k);
        let (poly, [basis, dual]) = if h == 8 {
            (27, [[1, 2, 4, 8, 16, 32, 64, 128, 0, 0, 0, 0, 0, 0, 0, 0]; 2])
        } else {
            (
                43,
                [
                    [1, 16845, 57388, 51255, 55560, 36437, 32397, 30837, 2, 33690, 49267, 36933, 45627, 7297, 64794, 61674],
                    [1, 256, 6663, 22598, 63379, 30451, 41817, 46404, 20262, 27382, 42253, 48470, 36126, 5006, 7033, 15425],
                ],
            )
        };
        let (mut points, mut over, mut a) = ([0; 32], [1; 32], 1usize);
        while a < 32 {
            points[a] = points[a & (a - 1)] ^ basis[a.trailing_zeros() as usize];
            // Euclid's algorithm: u a = r and v a = s all the way
            let (mut r, mut s, mut u, mut v) = (points[a], poly | 1u32 << h, 1, 0);
            while r > 1 {
                if r > s {
                    (r, s, u, v) = (s, r, v, u);
                } else {
                    let j = r.leading_zeros() - s.leading_zeros();
                    (s, v) = (s ^ r << j, v ^ u << j);
                }
            }
            assert!(r == 1 && u >> h == 0);
            over[a] = u;
            a += 1;
        }
        Level { h, k, sure: sure as u32, eta, longest, budget, poly: poly | 1 << h, basis, dual, points, over }
    }
    /// The product in GF(2^h); only the low h bits of `a` are read.
    fn mul<S: Lanes>(&self, s: S, a: u32, mut b: u32) -> u32 {
        let mut r = 0;
        for i in 0..self.h {
            r ^= b & s.neg(a << (31 - i));
            b = b << 1 ^ self.poly & s.neg(b << (32 - self.h));
        }
        r
    }
    /// a^(2^h - 2)
    fn inverse<S: Lanes>(&self, s: S, a: u32) -> u32 {
        (1..self.h).fold(1, |x, _| self.mul(s, self.mul(s, x, a), self.mul(s, x, a)))
    }
    /// 1 + (g mod (2^h - 1)), by adding up digits, which keeps a number from becoming zero.
    pub(crate) fn multiplier(&self, g: u32) -> u32 {
        (0..7).fold(g as u64 + 1, |x, _| (x >> self.h) + (x & ((1 << self.h) - 1))) as u32
    }
    /// From values at the first k points to coefficients, which are written as message bits from `at` on, as far as `msg` goes.
    fn put<S: Lanes>(&self, s: S, v: &mut [u32], msg: &mut [u8], at: usize) {
        for j in 1..self.k {
            for i in (j..self.k).rev() {
                v[i] = self.mul(s, v[i] ^ v[i - 1], self.over[i ^ (i - j)]);
            }
        }
        for j in (0..self.k - 1).rev() {
            for i in j..self.k - 1 {
                v[i] ^= self.mul(s, self.points[j], v[i + 1]);
            }
        }
        for b in 0..(self.k * self.h).min(8 * msg.len() - at) {
            msg[(at + b) / 8] |= ((v[b / self.h] >> (b % self.h)) as u8 & s.one()) << ((at + b) % 8);
        }
    }
}
impl MessageCode {
    pub(crate) const fn new(rows: usize, [cols, tall]: [usize; 2], clip: u32, upper: Level, lower: Level) -> MessageCode {
        let (per, low) = (cols * tall, (cols * tall / 8) as u32);
        assert!(rows < 32 && upper.k + 2 <= rows && lower.k + 2 <= rows && upper.h == 8 && lower.h == 16);
        assert!(low <= upper.sure && upper.sure <= clip && clip - low < 256 && rows * per < 1 << 15 && cols <= 6 && tall <= 128);
        MessageCode { rows, per, cols, clip, upper, lower }
    }
    /// Message bits that the code carries.
    pub(crate) const fn bits(&self) -> usize {
        self.upper.k * self.upper.h + self.lower.k * self.lower.h
    }
}

/// All ones if two numbers under 2^31 are equal. The hidden zero keeps the compiler from seeing a comparison.
#[inline(always)]
fn same<S: Lanes>(s: S, a: u32, b: usize) -> u32 {
    s.neg((a ^ b as u32 ^ s.neg(0)).wrapping_sub(1))
}
/// The pad of a row and the multipliers of its two levels.
pub(crate) type Mix = [u32; 3];
/// The number of each row. Bits past the end of `msg` are zero.
pub(crate) fn encode<S: Lanes>(s: S, p: &MessageCode, msg: &[u8], mix: &[Mix], x: &mut [u32]) {
    let mut at = 0;
    x.fill(0);
    for (l, f) in [(&p.upper, 1), (&p.lower, 2)] {
        for i in 0..p.rows {
            let mut v = 0;
            for j in (0..l.k).rev() {
                v = l.mul(s, l.points[i], v);
                for b in 0..l.h {
                    let n = at + j * l.h + b;
                    v ^= ((msg.get(n / 8).unwrap_or(&0) >> (n % 8) & s.one()) as u32) << b;
                }
            }
            x[i] = x[i] << l.h | l.mul(s, mix[i][f], v);
        }
        at += l.k * l.h;
    }
}

macro_rules! order { ($r:ident, $x:ident: $($i:literal $j:literal),*) => {$( ($x[$i], $x[$j]) = $r.order($x[$i], $x[$j]); )*}; }
/// In each block of `d` registers, `work` is done on `k` registers that lie d / k apart, from every start.
macro_rules! strided {
    ($r:ident, $p:ident, $d:expr, $k:literal, $x:ident => $work:expr) => {{
        let q = $d / $k * R::N;
        for p in $p.chunks_exact_mut($k * q) {
            // keeps the compiler from taking several blocks at once, which it does slowly and badly
            crate::sys::anew(p);
            for c in (0..q).step_by(R::N) {
                let mut $x = [$r.all(0); $k];
                for i in 0..$k {
                    $x[i] = $r.ld(p, c + i * q)
                }
                $work;
                for i in 0..$k {
                    $r.st(p, c + i * q, $x[i])
                }
            }
        }
    }};
}
/// Sorts, in each lane, every block of d >= 8 registers that rises and then falls, or falls and then rises.
fn merge<S: Lanes<Reg = R>, R: Reg>(s: S, p: &mut [u32], mut d: usize) {
    s.run(
        #[inline(always)]
        || {
            let r = s.reg();
            while d >= 32 {
                strided!(r, p, d, 4, x => { order!(r, x: 0 2, 1 3, 0 1, 2 3); });
                d /= 4;
            }
            if d == 16 {
                strided!(r, p, 16, 2, x => { order!(r, x: 0 1); });
            }
            strided!(r, p, 8, 8, x => { order!(r, x: 0 4, 1 5, 2 6, 3 7, 0 2, 1 3, 4 6, 5 7, 0 1, 2 3, 4 5, 6 7); });
        },
    )
}
/// Puts the least `want` numbers of `p` in order, in every lane of its first `want` registers (Batcher's network).
#[inline(always)]
fn sort<S: Lanes<Reg = R>, R: Reg>(s: S, p: &mut [u32], want: usize) {
    let (r, n) = (s.reg(), R::N);
    for at in (0..p.len()).step_by(want * n) {
        let (top, p) = p[..at + want * n].split_at_mut(at);
        strided!(r, p, 8, 8, x => { order!(r, x: 0 2, 1 3, 4 6, 5 7, 0 4, 1 5, 2 6, 3 7, 0 1, 2 3, 4 5, 6 7, 2 4, 3 5, 1 4, 3 6, 1 2, 3 4, 5 6); });
        for d in (3..want.ilog2()).map(|d| 1 << d) {
            for (a, b) in p.chunks_exact_mut(2 * d * n).map(|p| p.split_at_mut(d * n)) {
                for (a, b) in a.chunks_exact_mut(n).zip(b.rchunks_exact_mut(n)) {
                    let x = r.order(r.ld(a, 0), r.ld(b, 0));
                    r.st(a, 0, x.0);
                    r.st(b, 0, x.1);
                }
            }
            merge(s, p, d);
        }
        for (a, b) in top.chunks_exact_mut(n).zip(p.rchunks_exact(n)) {
            r.st(a, 0, r.order(r.ld(a, 0), r.ld(b, 0)).0);
        }
        merge(s, &mut top[..at.min(want * n)], want);
    }
    for j in 0..n.ilog2() {
        let (a, b) = p[..want * n].split_at_mut(want * n / 2);
        for (a, b) in a.chunks_exact_mut(n).zip(b.rchunks_exact_mut(n)) {
            let x = (r.ld(a, 0), r.ld(b, 0));
            r.st(a, 0, r.order(x.0, r.turn(x.1, 1 << j)).0);
            r.st(b, 0, r.order(x.1, r.turn(x.0, 1 << j)).0);
        }
        merge(s, &mut p[..want * n], want);
    }
}

/// What the search needs of a row: a head; the low and the high bytes of the sorted symbols; the scores of all upper symbols, or the distances of the slots;
/// and the sorted symbols, with their scores less the first in the high halves. Symbols are given by their coordinates; tables of bytes are `ready`.
type Row = [[u32; 64]; 13];
const PLANES: usize = 1;
const TABLE: usize = 3;
const LIST: usize = 9;
/// In the head: the first score, the row, the key by which rows are sorted (the reliability, negated); from 8 on, as maps, the product with
/// the point and what each byte of a symbol gives to each byte of its multiple.
const SCORE: usize = 0;
const POINT: usize = 1;
const DOUBT: usize = 2;

/// Scores and sorts the symbols of the rows, sorts the rows, and searches. `word` gets the symbols of the word found.
#[allow(clippy::too_many_arguments)]
fn level<S: Lanes>(
    s: S,
    p: &MessageCode,
    upper: bool,
    mem: Memory,
    threads: usize,
    mix: &[Mix],
    d: &[u8],
    word: &mut [u32],
) -> Result<(), Error> {
    let (l, n, rows, all) = (if upper { &p.upper } else { &p.lower }, S::Reg::N, p.rows, p.cols << SLOT);
    let (h, q, want) = (l.h, 1 << l.h, 1 << l.longest.max(4));
    // groups of 2^g symbols for the sort
    let g = if upper { 0 } else { 8 - l.longest.max(4).div_ceil(2) };
    let first = (q >> g).max(want * n);
    let (count, room) = (first.max(3 * want << g), slots::room(n, upper));
    let mut both = scratch::<u32>(rows * size_of::<Row>() / 2, mem)?;
    let (by_row, by_place): (&mut [Row], _) = both.as_chunks_mut().0.as_chunks_mut().0.split_at_mut(rows);
    let mut work = scratch::<u32>((count + room) * threads.min(rows), mem)?;
    let mut rooms: Vec<_> = work.chunks_mut(count + room).collect();
    // the upper scores of a row in parts, if whole rows cannot be dealt evenly
    let of = [1, 2].into_iter().find(|x| x * rows % rooms.len() == 0).unwrap_or(4);
    let mut scores = scratch::<u32>(if upper { rows * of * 64 } else { 0 }, mem)?;
    share(&mut rooms, scores.chunks_exact_mut(64).enumerate(), |work, (i, o)| {
        slots::upper_scores(s, p, &d[i / of * all..][..all], [i % of, of], &mut work[count..], o)
    });
    let (sure, shift) = if upper { (l.sure - p.per as u32 / 8, p.lower.h) } else { (l.sure, 0) };
    share(&mut rooms, by_row.iter_mut().enumerate(), |work, (i, row)| {
        let ((keys, room), pad, f) = (work.split_at_mut(count), (mix[i][0] >> shift) & (q as u32 - 1), mix[i][2 - upper as usize]);
        macro_rules! run {
            ($e:expr) => {
                s.run(
                    #[inline(always)]
                    || $e,
                )
            };
        }
        // the symbols of multiples
        let over = l.inverse(s, f);
        let (name, images) = (|e: usize| l.mul(s, over, e as u32), l.basis.map(|x| l.mul(s, x, f)));
        let (others, powers): (Vec<_>, [u32; 16]) = ((0..1 << g).map(|c| name(c * n)).collect(), from_fn(|b| l.mul(s, 1 << b, f)));
        match upper {
            true => run!({
                let (r, by) = (s.reg(), room.first_chunk_mut::<64>().unwrap());
                for c in (0..64).step_by(n) {
                    let mut x = [r.all(0xff_00ff); 2];
                    for y in scores[i * of * 64..].chunks_exact(64).take(of) {
                        x = [r.min16(x[0], r.ld(y, c) & r.all(0xff_00ff)), r.min16(x[1], r.odd8(r.ld(y, c)))];
                    }
                    r.st(by, c, x[0] | r.shl(x[1], 8));
                }
                ready(r, by);
                for c in (0..64).step_by(n) {
                    let e = r.shl(r.iota(c), 2);
                    let x = look(r, by, mul(r, [fill(r, e) | r.all(0x0302_0100)], r.all(f.wrapping_mul(ONES)))[0]);
                    r.st(&mut row[TABLE], c, x);
                    for j in 0..4 {
                        r.st(keys, 4 * c + j * n, r.shl(r.shr(x, 8 * j) & r.all(255), 8) | e ^ r.all(pad ^ j as u32));
                    }
                }
            }),
            // The least keys lie in the groups whose least keys are least. A group is one lane of 2^g registers.
            false => run!(slots::lower_keys(
                s,
                p,
                &d[i * all..][..all],
                g,
                &from_fn::<_, 16, _>(|x| pad ^ name(x)),
                name,
                [room, keys, row[TABLE..].as_flattened_mut()]
            )),
        }
        run!({
            let (r, n) = (s.reg(), S::Reg::N);
            keys[q >> g..first].fill(!0 >> 1);
            ready(r, row[TABLE..LIST].as_flattened_mut());
            // the symbols of the first 'want' keys, under a linear map
            macro_rules! list {
                ($keys:ident, $by:expr) => {{
                    let list = &mut row[LIST..].as_flattened_mut()[..want];
                    (0..want).for_each(|c| list[c] = $keys[c * n]);
                    for x in list.chunks_exact_mut(n) {
                        let (a, mut o) = (r.ld(x, 0) ^ r.all(pad), r.shl(r.sub(r.shr(r.ld(x, 0), h), r.all($keys[0] >> h)), 16));
                        for b in 0..h {
                            o = r.xor_and(o, r.bit(a, b), r.all($by[b]));
                        }
                        r.st(x, 0, o);
                    }
                    list
                }};
            }
            sort(s, &mut keys[..first], want);
            if !upper {
                let (keys, more) = keys.split_at_mut(want << g);
                let (names, scores) = more[..2 * want << g].split_at_mut(want << g);
                for (c, times) in list!(keys, powers).iter().enumerate() {
                    let name = keys[c * n] & 0xffff;
                    for x in (0..1 << g).step_by(n) {
                        r.st(names, c << g | x, r.all(name) ^ r.ld(&others, x));
                        r.st(scores, c << g | x, r.all(times & 0xffff) ^ r.shl(r.iota(x), n.ilog2() as usize));
                    }
                }
                search::score(r, row, p.cols, scores);
                for c in (0..want << g).step_by(n) {
                    r.st(keys, c, r.shl(r.ld(scores, c), h) | r.ld(names, c));
                }
                sort(s, keys, want);
            }
            list!(keys, l.dual);
            for (c, j) in (0..want).flat_map(|c| [(c, 0), (c, 1)]) {
                row[PLANES + j][c / 4] |= (row[LIST + c / 64][c % 64] >> (8 * j) & 255) << (c % 4 * 8);
            }
            ready(r, row[PLANES..TABLE].as_flattened_mut());
            let (cut, head) = (|x: u32| x.wrapping_sub(sure) & s.neg(x.wrapping_sub(sure)), &mut row[0]);
            (head[SCORE], head[POINT], head[DOUBT]) =
                (keys[0] >> h, i as u32, cut(keys[0] >> h).wrapping_sub(cut(keys[n] >> h)) << 5 | i as u32);
            linear(r, |b| p.upper.mul(s, 1 << b, i as u32), &mut head[8..]);
            (0..4).for_each(|j| linear(r, |b| images[j % 2 * 8 + b] >> (j / 2 * 8), &mut head[16 + 8 * j..]));
        });
    });
    drop(work);
    s.run(
        #[inline(always)]
        || {
            let r = s.reg();
            for row in &*by_row {
                let place = by_row.iter().fold(0u32, |x, o| x.wrapping_sub(s.neg(o[0][DOUBT].wrapping_sub(row[0][DOUBT]))));
                for (i, o) in by_place.iter_mut().enumerate() {
                    let here = r.all(same(s, place, i));
                    for (o, x) in o.as_flattened_mut().chunks_exact_mut(n).zip(row.as_flattened()[..64 * LIST + want].chunks_exact(n)) {
                        r.st(o, 0, r.xor_and(r.ld(o, 0), r.ld(x, 0), here));
                    }
                }
            }
        },
    );
    [search::<S, 2>, search::<S, 1>][upper as usize](s, p, mem, threads.min(16), by_place, word)
}

/// The message from the distances `d` of all slots, which are changed.
pub(crate) fn decode<S: Lanes>(
    s: S,
    p: &MessageCode,
    mem: Memory,
    threads: usize,
    mix: &[Mix],
    d: &mut [u8],
    msg: &mut [u8],
) -> Result<(), Error> {
    let mut word = scratch::<u32>(32, mem)?;
    level(s, p, true, mem, threads, mix, d, &mut word)?;
    s.run(
        #[inline(always)]
        || {
            // a length that the compiler does not know keeps the loops plain
            for (j, d) in d.chunks_exact_mut(d.len() / (p.rows * p.cols)).enumerate() {
                let r = p.upper.mul(s, word[j / p.cols], mix[j / p.cols][1]) << p.lower.h;
                slots::shift(s, d, slot(s, r, j % p.cols));
            }
        },
    );
    msg.fill(0);
    p.upper.put(s, &mut word, msg, 0);
    level(s, p, false, mem, threads, mix, d, &mut word)?;
    p.lower.put(s, &mut word, msg, p.upper.k * p.upper.h);
    Ok(())
}
