//! The message code.
use super::*;
use crate::keys::sealed::Sealed;
use crate::scheme::code::{self, MessageCode, ORDER, TRIED};
use crate::scheme::reg::Reg;
use crate::sys::crew;

/// The message, and what `TRIED` counts.
pub(super) struct List<'a>(pub &'a MessageCode, pub usize, pub usize, pub &'a [Mix], pub &'a [u8]);
impl Job for List<'_> {
    type Out = (Vec<u8>, (usize, u32));
    fn run<S: Lanes>(self, s: S) -> Self::Out {
        let List(p, mb, threads, g, y) = self;
        let mut msg = vec![9; mb];
        TRIED.set((0, 0));
        ORDER.set(0);
        code::decode(s, p, Memory::BestEffort, threads, g, &mut y.to_vec(), &mut msg).unwrap();
        (msg, TRIED.get())
    }
}
pub(super) fn numbers(p: &MessageCode, msg: &[u8], mix: &[Mix]) -> Vec<u32> {
    let mut x = vec![0; p.rows];
    code::encode(crate::scheme::lanes::Portable::new(), p, msg, mix, &mut x);
    x
}
fn product(h: usize, poly: u32, a: u32, b: u32) -> u32 {
    (0..h).rev().fold(0, |r, j| (r << 1 ^ (r >> (h - 1)) * poly) ^ (a >> j & 1) * b)
}
pub(super) fn slots(p: &MessageCode, r: u32) -> Vec<usize> {
    let (mul, q) = (|a, b| product(8, 0x11b, a, b), 256);
    (1..=p.cols as u32).map(|y| (r % q ^ mul(r / q % q, y) ^ mul(r / q / q, mul(y, y))) as usize).collect()
}

/// The rule as written: the words of all allowed patterns with their sums, in the natural order of the patterns.
fn plain(p: &MessageCode, l: &Level, d: &[Vec<u32>], pad: &[u32]) -> Vec<(u32, Vec<u32>)> {
    let mul = |a: u32, b: u32| product(l.h, l.poly, a, b);
    // x goes to the least root of the modulus of level 1
    let power = |a: u32, n: usize| (0..n).fold(1, |x, _| mul(x, a));
    let root = (0..).find(|&a| [0, 1, 3, 4, 8].iter().fold(0, |x, n| x ^ power(a, *n)) == 0).unwrap();
    let point: Vec<_> = (0..32).map(|i| (0..5).fold(0, |x, b| x ^ (i >> b & 1) * power(root, b))).collect();
    let over: Vec<u32> = point.iter().map(|&a| (1..1 << l.h).find(|&b| mul(a, b) == 1).unwrap_or(0)).collect();
    let (mut sorted, mut rows, mut out) = (vec![(0..1u32 << l.h).collect::<Vec<_>>(); p.rows], (0..p.rows).collect::<Vec<_>>(), vec![]);
    (0..p.rows).for_each(|i| sorted[i].sort_by_key(|&a| (d[i][a as usize], (a ^ pad[i]) % (1 << l.h))));
    rows.sort_by_key(|&i| !(d[i][sorted[i][1] as usize].min(l.sure) - d[i][sorted[i][0] as usize].min(l.sure)));
    let next = |s: &u64| Some((s | s - 1) + 1).map(|up| up | (up ^ s) >> (s.trailing_zeros() + 2));
    let length = |n: &usize| (usize::BITS - n.leading_zeros()) as usize;
    for set in core::iter::successors(Some((1 << l.k) - 1), next).take_while(|s| s >> p.rows == 0) {
        let places: Vec<_> = (0..p.rows).filter(|i| set >> i & 1 == 1).collect();
        let weight = |x: usize, i: usize| {
            places.iter().map(|&j| rows[j]).filter(|&j| j != i).fold(1, |w, j| mul(mul(w, point[x] ^ point[j]), over[i ^ j]))
        };
        let weights: Vec<Vec<_>> = (0..p.rows).map(|x| places.iter().map(|&i| weight(x, rows[i])).collect()).collect();
        // x is at least what the first two erased rows give if all rows before them are idle
        let before = (!set).trailing_zeros() + (!set & (!set - 1)).trailing_zeros() - 1;
        let most: Vec<_> = (1..)
            .zip(l.budget)
            .map(|(n, c)| c.iter().skip((2 * (l.k - n)).saturating_sub(before as usize)).max().map_or(0, |c| *c as usize))
            .collect();
        let mut todo = vec![vec![]];
        while let Some(index) = todo.pop() {
            let (n, top) = (index.iter().filter(|&&n| n > 0).count(), index.iter().map(length).max().unwrap_or(0));
            let cost = index.iter().map(length).sum::<usize>() + l.eta * top;
            if index.len() < l.k {
                let fits =
                    (1..=l.longest).take_while(|len| most[n..].iter().any(|&c| cost + len + l.eta * len.saturating_sub(top) <= c)).count();
                todo.extend((0..1 << fits).map(|n| [&index[..], &[n]].concat()));
                continue;
            }
            let idle = |i| places.iter().zip(&index).any(|x| x == (&i, &0));
            let x: usize = (0..p.rows).filter(|&i| !idle(i)).take(2).map(|i| (i..p.rows).filter(|&j| idle(j)).count()).sum();
            if n == 0 || cost <= l.budget[n - 1].get(x).map_or(0, |c| *c as usize) {
                let w: Vec<_> = weights
                    .iter()
                    .map(|w| w.iter().zip(&places).zip(&index).fold(0, |v, ((w, &i), &n)| v ^ mul(*w, sorted[rows[i]][n])))
                    .collect();
                let pattern: Vec<_> = (0..p.rows).map(|i| places.iter().position(|x| *x == i).map(|j| index[j] as u8)).collect();
                out.push((pattern, (0..p.rows).map(|i| d[i][w[i] as usize]).sum(), w));
            }
        }
    }
    out.sort();
    out.into_iter().map(|x| (x.1, x.2)).collect()
}
/// The first word with the least score, and whether another word has this score.
fn first(all: &[(u32, Vec<u32>)]) -> (&Vec<u32>, bool) {
    let x = all.iter().min_by_key(|x| x.0).unwrap();
    (&x.1, all.iter().any(|y| y.0 == x.0 && y.1 != x.1))
}
/// All back ends, and the portable code without look-ups.
fn ways(
    p: &MessageCode,
    mb: usize,
    g: &[Mix],
    y: &[u8],
    threads: usize,
    hands: usize,
    mut f: impl FnMut(Option<Backend>, (Vec<u8>, (usize, u32))),
) {
    here().for_each(|b| f(Some(b), crew(hands, || dispatch(b, List(p, mb, threads, g, y)))));
    if threads == 1 {
        let mut s = crate::scheme::lanes::Portable::new();
        s.shuffle = None;
        f(None, List(p, mb, 1, g, y).run(s));
    }
}
fn against_plain(p: &MessageCode, n: u8, rate: u8, other: u8) {
    against(p, n, rate, other, [1, 0]);
}
/// Same number of patterns, same sum of squared scores, on one thread the same order of scores, and the first word with the least score. Returns whether there were ties on the two levels.
/// Distances are sums of bits that are 1 with chance `rate` / 256 in the slots of some messages, which share their first bytes, and `other` / 256 elsewhere; 255 is certainty.
fn against(p: &MessageCode, n: u8, rate: u8, other: u8, [words, shared]: [usize; 2]) -> [bool; 2] {
    let (tall, mb, u, low, q) = (p.per / p.cols, p.bits().div_ceil(8), p.lower.h, p.per as u32 / 8, 256);
    let (r, ones) = (stream(p.rows * p.per * q + 500, 92, &[&[n]]), vec![[0, 1, 1]; p.rows]);
    let (r, rest) = r.split_at(p.rows * p.per * q);
    let g: Vec<_> = rest[64..]
        .as_chunks()
        .0
        .as_chunks()
        .0
        .iter()
        .take(p.rows)
        .map(|g: &[_; 3]| g.map(u32::from_le_bytes))
        .map(|[a, b, c]| [a, p.upper.multiplier(b), p.lower.multiplier(c)])
        .collect();
    let message =
        |j: usize| if j == 0 { rest[..64].to_vec() } else { [&rest[..shared], &stream(64 - shared, 91, &[&[n, j as u8]])].concat() };
    let sent: Vec<Vec<_>> = (0..words).map(|j| numbers(p, &message(j), &g).iter().flat_map(|&x| slots(p, x)).collect()).collect();
    let y: Vec<_> = r
        .chunks(tall)
        .enumerate()
        .map(|(n, r)| (r, [other, rate][sent.iter().any(|x| x[n / q] == n % q) as usize]))
        .map(|(r, rate)| r.iter().filter(|&&r| r < rate || rate == 255).count() as u8)
        .collect();
    // the distances of the numbers r with a given upper symbol; entry a of 'moved[j][s]' is that of slot s + a
    let moved: Vec<Vec<[u16; 256]>> = y.chunks(q).map(|y| (0..q).map(|s| core::array::from_fn(|a| y[s ^ a] as u16)).collect()).collect();
    let (times, all): (_, Vec<_>) =
        (|l: &Level, a: u32, f: u32| product(l.h, l.poly, a, f) as usize, (0..1 << 16).map(|r| slots(p, r << 8)).collect());
    let sums =
        |s: &Vec<usize>, i: usize| s.iter().zip(&moved[i * p.cols..]).fold([0; 256], |x, (s, y)| core::array::from_fn(|a| x[a] + y[*s][a]));
    let part = |i: usize, a: u32| all[times(&p.upper, a, g[i][1]) * q..][..q].iter().map(|s| sums(s, i)).collect::<Vec<_>>().concat();
    let d: Vec<Vec<_>> =
        (0..p.rows).map(|i| (0..1 << p.upper.h).map(|a| (*part(i, a).iter().min().unwrap() as u32).clamp(low, p.clip)).collect()).collect();
    let upper = plain(p, &p.upper, &d, &g.iter().map(|g| g[0] >> u).collect::<Vec<_>>());
    let top = first(&upper);
    let d: Vec<Vec<_>> = (0..p.rows)
        .map(|i| (i, part(i, top.0[i])))
        .map(|(i, x)| (0..1 << u).map(|a| x[times(&p.lower, a, g[i][2])] as u32).collect())
        .collect();
    let lower = plain(p, &p.lower, &d, &g.iter().map(|g| g[0]).collect::<Vec<_>>());
    let (sums, order) = upper
        .iter()
        .map(|w| w.0 - low * p.rows as u32)
        .chain(lower.iter().map(|w| w.0))
        .fold((0u32, 0u32), |(s, o), x| (s.wrapping_add(x * x), o.wrapping_mul(31).wrapping_add(x)));
    let word: Vec<_> = top.0.iter().zip(first(&lower).0).map(|(a, b)| a << u | b).collect();
    for threads in [1, [3, 64][n as usize % 2]] {
        ways(p, mb, &g, &y, threads, threads - n as usize / 2 % 2 * threads, |b, (msg, tried)| {
            assert!(
                numbers(p, &msg, &ones) == word && tried == (upper.len() + lower.len(), sums) && (threads > 1 || ORDER.get() == order),
                "{b:?} {n}"
            )
        });
    }
    [top.1, first(&lower).1]
}
#[test]
fn decoder_against_the_rule() {
    // eight lines in C; 31 rows; the longest lists; few and many erasures; no line in C, and lines that rise; few columns
    const NINE: &[u8] = &[9; 9];
    let deep = MessageCode::new(
        10,
        [3, 30],
        30,
        Level::new([8, 8, 25, 1, 2], &[NINE; 8]),
        Level::new([16, 8, 30, 0, 3], &[&[3], &[4], &[4], &[5], &[6], &[7], &[8, 7], &[9]]),
    );
    let small = MessageCode::new(
        6,
        [4, 25],
        34,
        Level::new([8, 1, 30, 0, 8], &[&[8]]),
        Level::new([16, 4, 35, 1, 3], &[&[4, 6, 0, 2], &[0, 3], &[4], &[5]]),
    );
    let many =
        MessageCode::new(17, [3, 30], 30, Level::new([8, 9, 25, 1, 2], &[&[4, 2]]), Level::new([16, 10, 30, 0, 3], &[&[3, 2, 1], &[3]]));
    let even = MessageCode::new(
        12,
        [2, 30],
        24,
        Level::new([8, 7, 20, 0, 1], &[]),
        Level::new([16, 6, 22, 0, 2], &[&[2], &[2], &[3], &[4], &[5], &[7]]),
    );
    let upper = MessageCode::new(
        29,
        [4, 20],
        26,
        Level::new([8, 3, 22, 0, 4], &[&[4; 5], &[4; 3]]),
        Level::new([16, 2, 28, 0, 3], &[&[3, 2, 1], &[3]]),
    );
    let six = |k, c| MessageCode::new(13, [5, 30], 54, Level::new([8, 2, 50, 0, 6], &[&[6; 3], &[5]]), Level::new([16, k, 55, 0, 7], c));
    // levels that differ in the number of rows or in the longest index alone
    let like = |rows, most| {
        MessageCode::new(
            rows,
            [3, 30],
            30,
            Level::new([8, 5, 25, 0, most], &[&[4, 4, 3, 3, 2, 2, 2, 1, 1], &[6, 5, 4, 4, 3, 3, 2], &[6, 5, 4]]),
            Level::new([16, 7, 30, 0, most], &[&[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], &[5, 5, 4, 4, 3]]),
        )
    };
    [like(11, 3), like(12, 3), like(12, 4)].iter().for_each(|p| (against_plain(p, 32, 40, 128), against_plain(p, 33, 90, 128)).0);
    [upper, six(7, &[&[5, 4, 3, 2, 1, 1, 1], &[3, 2]]), six(9, &[&[7, 3, 2, 1], &[4, 2]])]
        .iter()
        .for_each(|p| against_plain(p, 31, 60, 128));
    for (n, rate) in [0, 30, 60, 80, 95, 110, 128, 255].into_iter().enumerate() {
        [small, Tn::PLAN.code, Tk::PLAN.code, Tl::PLAN.code].iter().for_each(|p| against_plain(p, n as u8, rate, 128));
    }
    [(deep, 50), (many, 40), (even, 60), (Tw::PLAN.code, 60), (To::PLAN.code, 90), (ShannonKem1::PLAN.code, 92)]
        .iter()
        .for_each(|(p, rate)| against_plain(p, 30, *rate, 128));
    // five and six columns of 128 cells; distances near the ends
    let five =
        MessageCode::new(31, [5, 128], 335, Level::new([8, 1, 250, 0, 7], &[&[7]]), Level::new([16, 2, 300, 0, 2], &[&[2, 2, 2], &[3]]));
    for (p, (rate, other)) in [five, Tm::PLAN.code].iter().flat_map(|p| {
        [(0, 128), (105, 128), (0, 40), (0, 2), (100, 140), (250, 254), (250, 255), (0, 255), (255, 255), (0, 0)].map(|r| (p, r))
    }) {
        against_plain(p, rate, rate, other);
    }
}
/// Several words have the least score: planted ones, where all rows are equally sure, and by chance in lists of over 128 registers.
#[test]
fn planted_ties() {
    for (p, words, levels) in [(Tk::PLAN.code, 3, 2), (Tm::PLAN.code, 9, 2), (Tn::PLAN.code, 2, 2), (ShannonKem1::PLAN.code, 7, 1)] {
        assert!((0..levels).all(|l| (0..4).filter(|&n| against(&p, n, 0, 255, [words, l * p.upper.k])[l]).count() > 1), "{words}");
    }
    let wide =
        MessageCode::new(10, [3, 8], 24, Level::new([8, 2, 24, 0, 4], &[&[4; 3], &[8]]), Level::new([16, 2, 24, 0, 4], &[&[4; 3], &[8]]));
    let narrow = MessageCode::new(31, [2, 1], 2, Level::new([8, 1, 2, 0, 1], &[]), Level::new([16, 1, 2, 0, 8], &[&[8]]));
    for (p, l, rate) in [(wide, 0, 200), (narrow, 1, 30)] {
        assert!((0..8).filter(|&n| against(&p, n, rate, rate, [1, 0])[l]).count() > 1, "{l}");
    }
}
/// Some upper scores of each shape of table against the rule, with distances from near both ends and between.
#[test]
fn upper_tables() {
    struct Table<'a>(&'a MessageCode, &'a [u8], [usize; 2]);
    impl Job for Table<'_> {
        type Out = Vec<u32>;
        fn run<S: Lanes>(self, s: S) -> Vec<u32> {
            let mut out = vec![0; 512];
            code::upper_scores(s, self.0, self.1, self.2, &mut vec![7; code::room(S::Reg::N, true)], &mut out);
            out
        }
    }
    let shape = |z, clip| MessageCode::new(3, z, clip, Level::new([8, 1, clip as usize, 0, 1], &[]), Level::new([16, 1, 1, 0, 1], &[]));
    for (p, n) in
        [ShannonKem1::PLAN.code, ShannonKem5::PLAN.code, To::PLAN.code, shape([5, 128], 335), shape([6, 128], 351), shape([4, 90], 160)]
            .iter()
            .flat_map(|p| (0..4).map(move |n| (p, n)))
    {
        let (tall, u, q) = ((p.per / p.cols) as u8, p.lower.h, 256);
        let (r, at) = (stream(2 * p.cols * q, 93, &[&[n]]), stream(12, 94, &[&[n]]));
        let d: Vec<_> = r
            .as_chunks()
            .0
            .iter()
            .map(|&[a, b]| {
                [
                    tall / 4 + a % (tall / 2),
                    if b < 20 { a % (tall + 1) } else { tall },
                    if b < 9 { a % 6 } else { tall - a % 30 },
                    tall - a % 2,
                ][n as usize]
            })
            .collect();
        let least = |x: Vec<u32>, y: Vec<u32>| {
            x.iter().zip(y).map(|(x, y)| (0..4).map(|i| (x & 255 << (8 * i)).min(y & 255 << (8 * i))).sum()).collect()
        };
        let got: Vec<_> = here()
            .zip(n..)
            .map(|(b, of)| (b, 1 << (of % 3)))
            .map(|(b, of)| (0..of).map(|i| dispatch(b, Table(p, &d, [i, of]))).reduce(least).unwrap())
            .collect();
        for e in at.as_chunks().0.iter().map(|x| u16::from_le_bytes(*x) as u32 % (1 << p.upper.h)) {
            let least = (e << u..e + 1 << u)
                .step_by(q)
                .map(|r| slots(p, r))
                .flat_map(|s| (0..q).map(|a| s.iter().zip(d.chunks(q)).map(|(s, d)| d[s ^ a] as u32).sum::<u32>()).min())
                .min();
            assert_eq!(
                got[0][e as usize / 4] >> (e % 4 * 8) & 255,
                least.unwrap().clamp(p.per as u32 / 8, p.clip) - p.per as u32 / 8,
                "{p:?} {n}"
            );
        }
        assert!(got.iter().all(|x| *x == got[0]), "{p:?} {n}");
        // one near number among far ones: each bit alone, with the next, with all under it, and other numbers
        let (all, b) = (u + p.upper.h, here().nth(n as usize % 2).unwrap_or(Backend::Portable));
        for r in
            (0..all).map(|i| [1u32 << i, 3 << i, (2 << i) - 1, 0x9e37_79b9u32.wrapping_mul(i as u32 + 1) >> 2][n as usize] % (1 << all))
        {
            let mut d = vec![tall; p.cols * q];
            slots(p, r).iter().enumerate().for_each(|(c, s)| d[c * q + s] = tall / 8 + 2 + c as u8);
            let (sum, got) = (d.chunks(q).map(|d| *d.iter().min().unwrap() as u32).sum::<u32>(), dispatch(b, Table(p, &d, [0, 1])));
            assert!(
                (0..1 << p.upper.h)
                    .all(|e| got[e as usize / 4] >> (e % 4 * 8) & 255 == if e == r >> u { sum } else { p.clip } - p.per as u32 / 8),
                "{p:?} {r}"
            );
        }
    }
}
#[test]
#[cfg(target_arch = "x86_64")]
fn narrow_lanes() {
    use crate::{scheme::reg::narrow, sys::base};
    for (a, b) in
        (0..1 << 16).map(|n: u32| (n % 256 * 0x0101_0101 ^ 0x00ff_8000, n / 256 * 0x0101_0101 ^ 0xff00_0000)).map(|(a, b)| ([a; 8], [b; 8]))
    {
        assert!(base::add8(a, b) == narrow::add8(a, b) && base::over8([0; 8], b) == narrow::over8([0; 8], b));
        let [a, b] = [a, b].map(|x| x.map(|x| x & 0x7fff_7fff));
        assert_eq!(base::min16(a, b), narrow::min16(a, b));
    }
}
/// The word sent has a long ending, or wins after one that has.
#[test]
fn parts_agree() {
    for (p, bad) in
        [ShannonKem3::PLAN.code, ShannonKem5::PLAN.code].iter().flat_map(|p| [0x7f, 0x3f0, 0xf800, 0x1111, 0x500].map(|x| (p, x)))
    {
        // the rows in 'bad' seem surest, and their first lower symbols are wrong
        let (g, msg) = (vec![[5, 3, 7]; p.rows], stream(p.bits() / 8, 93, &[]));
        let mut y: Vec<_> = stream(p.rows * p.cols << SLOT, 93, &[]).iter().map(|x| 100 + x % 29).collect();
        for (i, x) in numbers(p, &msg, &g).iter().enumerate() {
            for (x, d) in [(*x, 45), (x ^ (bad >> i & 1) * (0x101 + i as u32), (!bad >> i & 1) as u8 * (24 + i as u8 / 2))] {
                slots(p, x).iter().enumerate().for_each(|(c, s)| y[(i * p.cols + c) << SLOT | s] = d);
            }
        }
        let run = |(b, threads)| dispatch(b, List(p, msg.len(), threads, &g, &y));
        let one = run((Backend::Avx512, 1));
        assert!(one.0 == msg && here().zip([16, 3, 2]).map(run).all(|x| x == one), "{bad}");
    }
}

/// With two erasures a plan has one set, so that a part goes on with any later plan.
#[test]
fn parts_skip_plans() {
    const C: &[&[u8]] = &[&[6, 6, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 2], &[4; 20], &[5; 20], &[5; 20]];
    for rows in [10, 11] {
        let p = MessageCode::new(rows, [2, 30], 24, Level::new([8, rows - 2, 20, 0, 6], C), Level::new([16, 1, 22, 0, 1], &[]));
        let (g, y): (_, Vec<_>) = (
            vec![[5, 3, 7]; rows],
            stream(rows << 9, 93, &[]).iter().enumerate().map(|(i, x)| if i % 256 == 0 { 0 } else { 8 + x % 20 }).collect(),
        );
        let run = |threads| dispatch(here().next().unwrap(), List(&p, 13, threads, &g, &y)).1;
        assert!((2..=16).map(run).all(|x| x == run(1)), "{rows}");
    }
}

#[test]
fn without_look_ups() {
    for (p, n) in [Tk::PLAN, Tl::PLAN, Tm::PLAN, Tw::PLAN, ShannonKem1::PLAN].iter().zip(1..) {
        let (g, mut s) = (mix(p, &[n; 80]), crate::scheme::lanes::Portable::new());
        let mut y: Vec<_> = stream(p.b.l << SLOT, 97, &[]).iter().map(|x| p.a.l as u8 - x % (p.a.l as u8 / 2)).collect();
        numbers(&p.code, &y, &g)
            .iter()
            .flat_map(|x| slots(&p.code, *x))
            .enumerate()
            .skip(p.code.cols)
            .for_each(|(j, a)| y[j << SLOT | a] = j as u8 % 9);
        s.shuffle = None;
        assert_eq!(List(&p.code, p.mb, n as usize, &g, &y).run(s), dispatch(Backend::Avx2, List(&p.code, p.mb, 1, &g, &y)));
    }
}
fn decoder_lines<R: KemSet>(kind: &str, o: Options) {
    let (p, wide) = (&R::PLAN, |x: &[u8]| u128::from_le_bytes(x.try_into().unwrap()));
    let u = stream(16 * p.b.l << SLOT, 0, &[p.id(), &[2]]);
    for l in more(kind, R::ID) {
        let (tag, y, keep) = (unhex(&l[2]), unhex(&l[4]), wide(&unhex(&l[5])));
        let entry = |(n, u): (u32, &[u8])| {
            (wide(&stream(128, 18, &[p.id(), &tag, &(n / 64 * 8 + n % 8).to_le_bytes()])[n as usize / 8 % 8 * 16..][..16]) ^ wide(u) & keep)
                & !0 >> (128 - p.a.l)
        };
        let table: Vec<_> = (0..).zip(u.chunks(16)).map(entry).flat_map(|x| [x as u64, (x >> 64) as u64]).collect();
        let y: Vec<_> = (0..R::PLAN.cells).map(|c| y[c / 8] >> (c % 8) & 1).collect();
        let (g, y) = (mix(p, &tag), dispatch(o.backend, Seen(how(p, o), &table, &[&[0; SALT], &tag[..]].concat(), Err(&y))));
        let (mut got, tried) = crew(o.threads, || dispatch(o.backend, List(&R::PLAN.code, R::PLAN.mb, o.threads, &g, &y)));
        assert!(tried.0 == more("patterns", R::ID)[0].iter().map(|n| n.parse::<usize>().unwrap()).sum());
        got[R::PLAN.mb - 1] &= R::PLAN.last;
        assert_eq!(hex(&got), l[3], "level {} {}", l[0], l[1]);
    }
}
/// Everything in vectors/ that depends on the back end.
fn all_vectors<R: KemSet>(o: Options) {
    vectors::<R>("kem.txt", o);
    flip_lines::<R>(o);
    decoder_lines::<R>("decode", o);
    decoder_lines::<R>("tie", o);
}
#[test]
fn toys() {
    fn one<R: KemSet>(o: Options) {
        all_vectors::<R>(o);
        tamper::<R>(5, o);
    }
    for o in here().flat_map(|b| [1, 3].map(|threads| Options { threads, ..options(b) })) {
        [one::<Tk>, one::<Tl>, one::<Tm>, one::<Tn>, one::<To>].iter().for_each(|f| f(o));
    }
    // rows in two parts
    here().for_each(|b| decoder_lines::<Tm>("decode", Options { threads: 2, ..options(b) }));
}
macro_rules! full_size {
    ($($(#[$a:meta])* $f:ident $b:ident $p:ident $threads:literal;)*) => {$(
        #[test] $(#[$a])* fn $f() {
            all_vectors::<$p>(Options { threads: $threads, ..options(Backend::$b) })
        }
    )*};
}
full_size! {
    level_1_avx512 Avx512 ShannonKem1 1;
    level_3_avx512 Avx512 ShannonKem3 2;
    level_5_avx512 Avx512 ShannonKem5 1;
    level_1_avx2 Avx2 ShannonKem1 2;
    level_3_avx2 Avx2 ShannonKem3 1;
    level_5_avx2 Avx2 ShannonKem5 2;
    level_1_portable Portable ShannonKem1 1;
    #[ignore = "slow"] level_3_portable Portable ShannonKem3 1;
    #[ignore = "slow"] level_5_portable Portable ShannonKem5 1;
}
/// The sets are those of the second implementation, and so are the points.
#[test]
fn parameters() {
    let text = include_str!("../../../second/parameters.txt");
    for p in [ShannonKem1::PLAN, ShannonKem3::PLAN, ShannonKem5::PLAN, Tk::PLAN, Tl::PLAN, Tm::PLAN, Tn::PLAN, To::PLAN] {
        let (c, [b2, b3], id) = (p.code, p.caps, p.id);
        let (m, mut x) = (8 * p.mb - p.last.leading_zeros() as usize, vec![0; c.upper.k + 3]);
        (x[1], x[c.upper.k + 2]) = (1, 1);
        assert!(numbers(&c, &x, &[[0, 1, 1]; 32]).iter().zip(0..).map(|(x, i)| (x ^ i << 16).to_string()).eq(more("point", id).remove(0)));
        let sizes = format!("{} {} {} {} {} {m} {}", p.a.k, p.a.t, p.b.t, p.a.l, p.b.l, p.links);
        assert!(text.contains(&format!("set {id:x} {sizes} {} {} {} {b2} {b3} {}\n", c.rows, c.clip, p.top, p.key)));
        for (n, l) in [(1, c.upper), (2, c.lower)] {
            let table = format!("{:?}", l.budget).replace("],", ";").replace(['[', ']', ','], "");
            let numbers = format!("{} {} {} {} {} {}", l.h, l.poly - (1 << l.h), l.k, l.sure, l.eta, l.longest);
            assert!(text.contains(&format!("level {id:x} {n} {numbers} : {table}\n")));
        }
    }
}
