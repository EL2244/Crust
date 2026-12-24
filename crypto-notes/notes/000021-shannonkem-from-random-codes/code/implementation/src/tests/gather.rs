//! The recipient's product, and the slot strings.
use super::*;
use crate::keys::sealed::Sealed;
use crate::scheme::gather::{grid, lines, Pass};
use crate::scheme::lanes::Job;
use crate::scheme::products::syndromes;
use crate::sys::dispatch;

/// The first words of row i, by plain code.
pub(crate) fn row(i: usize, words: usize) -> Vec<u64> {
    let mut x = vec![[0; 8]; words];
    xof(x.as_flattened_mut(), 26, &[&[9], &[7; 40], &(i as u32).to_le_bytes()]);
    x.into_iter().map(u64::from_le_bytes).collect()
}
/// lg of a bound on the chance that the steps of scheme/gather.rs lack room, for l independent uniform words.
/// Given its size M, the set of places in use is uniform. Step 1 fails on an increasing event of this set, so at a factor 2 places are independent with chance M / 2k,
/// and then the loads on a line are independent in each direction. In step 2, n <= a given pairs (word, kept cell) all hold with chance at most (t / (M - a))^n.
/// A kept table has `per` registers.
fn lacks_room(k: usize, t: usize, l: usize, [wide, regs]: [usize; 2], per: usize) -> [f64; 2] {
    let (mut size, tiny) = (vec![1.], 0.5f64.powi(450));
    for _ in 0..l {
        let mut next = vec![0.; size.len() + t];
        for (u, &p) in size.iter().enumerate().filter(|x| *x.1 > tiny) {
            let mut p = (0..t).fold(p, |p, x| p * (2 * k - u - x) as f64 / (2 * k - x) as f64);
            for j in 0..=t.min(u) {
                next[u + t - j] += p;
                p *= ((u - j) * (t - j)) as f64 / ((j + 1) * (2 * k - u - t + j + 1)) as f64;
            }
        }
        size = next;
    }
    let (lost, choose) =
        (tiny * (l * (l * t + 1)) as f64, |of: usize, n: usize| (0..n).fold(1., |o, i| o * (of - i) as f64 / (i + 1) as f64));
    // the chance that what h loads have over `cut` adds up to i, or to more for i = 33
    let sums = |p: &[f64], h: usize, cut: usize| {
        (0..h).fold(vec![1.], |s, _| {
            let mut o = vec![0.; 34];
            s.iter().enumerate().for_each(|(i, s)| p.iter().enumerate().for_each(|(x, p)| o[33.min(i + x.saturating_sub(cut))] += s * p));
            o
        })
    };
    let left = |p: Vec<f64>, h: usize| {
        let from = |j: usize| {
            sums(&p, h - 1, j - 1)
                .iter()
                .enumerate()
                .map(|(y, s)| s * p[j.max((j + 16).saturating_sub(y)).min(33)..].iter().sum::<f64>())
                .sum()
        };
        let from: Vec<f64> = (0..34).map(|j| if j == 0 { 1. } else { from(j) }).collect();
        from.windows(2).map(|x| (x[0] - x[1]).max(0.)).collect()
    };
    let ([n, second, third, pairs], a) = (lines(k / 64, wide), 16 * regs + 1);
    let first = size
        .chunks(128)
        .enumerate()
        .map(|(n, c)| (128. * (n + 1) as f64 / (2 * k) as f64, c.iter().sum::<f64>()))
        .filter(|x| x.1 > 0.)
        .map(|(p, c)| {
            let load = (0..33).map(|x| choose(32, x) * p.powi(x as i32) * (1. - p).powi(32 - x as i32)).collect();
            // the factor 2 times the number of lines
            c * third as f64 * sums(&left(left(load, 2), wide), second / 2, 0)[33]
        });
    // a kept table of lines of the first direction draws from 64 fixed columns for each, which count in place of its cells, at t / 2k each; such pairs are taken first, and given them the bound for kept cells still holds
    let order: Vec<_> = (0..n).step_by(wide).flat_map(|x| (x..n.min(x + wide)).map(|_| true).chain([false; 2])).collect();
    let plain = order.chunks_exact(per).filter(|x| x[0] && x[per - 1]).count();
    // If lanes lack, word i has d_i cells in some kept table or d_i = 1, for some d_i of sum a. Write each factor of z^a as z + the sum of z^d - z^(d - 1) over 1 < d <= d_i.
    let last =
        (0..size.len()).step_by(32).filter(|&m| size[m] > 0.).flat_map(|m| (8..80).map(move |z| (m, z as f64 / 4.))).map(|(m, z)| {
            let w = |d| {
                (4 * pairs / per - plain) as f64 * choose(16 * per, d) * (t as f64 / (m - a) as f64).powi(d as i32)
                    + plain as f64 * choose(64 * per, d) * (t as f64 / (2 * k) as f64).powi(d as i32)
            };
            let one = z + (2..=16 * per).map(|d| w(d).min(1.) * (z - 1.) * z.powi(d as i32 - 1)).sum::<f64>();
            (l as f64 * one.log2() - a as f64 * z.log2()).exp2() + size[..m].iter().sum::<f64>()
        });
    [first.sum(), last.fold(1., f64::min)].map(|x| (x + lost).log2())
}
/// The overlap test and the bias of the sampler cost a factor under 1.06.
#[test]
fn room_suffices() {
    for p in [ShannonKem1::PLAN, ShannonKem3::PLAN, ShannonKem5::PLAN] {
        let (k, t, l, need) = (p.a.k, p.a.t, p.a.l, p.rare + 48);
        for per in [1, 2] {
            let [a, b] = lacks_room(k, t, l, grid(k, t, l, per == 1).unwrap(), per);
            assert!((a.exp2() + b.exp2()).log2() < -0.1 - need as f64, "{k} {a} {b}");
        }
    }
}
/// Whether the plan has room, by the rules that `lacks_room` assumes.
fn has_room<S: Lanes>(s: S, w: &Words, l: usize, [wide, regs]: [usize; 2]) -> bool {
    let ([n, second, third, pairs], mut cell) = (lines(w.hi(0).len(), wide), [0; 64]);
    for b in 0..64 {
        let x = s.run(|| s.cells([1 << b, 0, 0, 0, 0, 0, 0, 0].map(|x| s.splat64(x))).map(|x| s.test(x, 0) as u64));
        cell[(x[0] | x[1] << 16 | x[4] << 32 | x[5] << 48).trailing_zeros() as usize] = b;
    }
    let has = |i: usize, c: usize| w.hi(i).get(c / 64).is_some_and(|x| x >> cell[c % 64] & 1 == 1);
    let mut left: Vec<Vec<_>> = (0..2 * n).map(|j| (32 * j..32 * j + 32).filter(|&c| (0..l).any(|i| has(i, c))).collect()).collect();
    let (mut kept, per) = (vec![vec![]; 4 * pairs], if S::DRAW == 1 { 1 } else { 2 });
    for d in 0..4 {
        let place = |j: usize| {
            [j / 2 + j / 2 / wide * 2, n.min((j / 2 / wide + 1) * wide) + j / 2 / wide * 2 + j % 2, n + second + 2 * j % third + d % 2]
                [d.min(2)]
        };
        for x in 0..4 * pairs {
            let mut on: Vec<_> = left.iter_mut().enumerate().filter(|j| place(j.0) == x).map(|j| j.1).collect();
            let level = (0..).find(|&v| on.iter().map(|c| c.len().saturating_sub(v)).sum::<usize>() <= 16).unwrap();
            let mut room = 16;
            for c in &mut on {
                let from = if d == 2 { c.len().saturating_sub(room) } else { level.min(c.len()) };
                room -= c.len() - from;
                kept[x / per].extend(c.split_off(from));
            }
        }
    }
    left.concat().is_empty()
        && (0..l).map(|i| kept.iter().map(|x| x.iter().filter(|&&c| has(i, c)).count()).fold(1, usize::max)).sum::<usize>() <= 16 * regs
}
/// Words whose first places lie `step` apart from column `from` on. With a grid, the product of scheme/gather.rs, if it has room; else that of `syndromes`.
struct Product([usize; 3], [usize; 3], Option<[usize; 2]>);
impl Job for Product {
    type Out = bool;
    fn run<S: Lanes>(self, s: S) -> bool {
        let Product([k, t, l], [crowd, from, step], grid) = self;
        let (mut raw, mut y, mut table, mut sums, mem) =
            (vec![0; 8 * l * t], vec![0; l * k / 8], vec![0; 4096], [0; 4], Memory::BestEffort);
        xof(&mut raw, 94, &[]);
        raw.chunks_mut(8).filter(|_| crowd > 0).for_each(|x| x[1..].fill(0));
        raw.chunks_mut(8).enumerate().take(crowd).for_each(|(n, x)| x.copy_from_slice(&(k + from + n * step - n % t).to_le_bytes()));
        let (w, m, threads) = (Drawn::new(s, k, t, &raw), Matrix::new(k, &[7; 40], &[9]), 1 + k / 64 % 5);
        match grid {
            Some(grid) if const { S::DRAW > 0 } => {
                let pass = Pass::new(s, k, l, grid, mem, &w).unwrap();
                assert_eq!(pass.is_some(), has_room(s, &w, l, grid));
                let Some(pass) = pass else { return false };
                pass.products(s, mem, threads, &m, &mut y, &mut table, &mut sums).unwrap()
            }
            _ => syndromes(s, k, l, mem, threads, &m, &w, &mut y, &mut table, &mut sums).unwrap(),
        }
        for r in (0..k + 2048).step_by(if crowd > 0 { 37 } else { 1 }) {
            let row = row(r, k / 64 + 2);
            let bit = |c: usize| row[c / 64] >> (c % 64) & 1;
            for i in 0..l {
                let x = w.places(i).iter().map(|&p| p as usize).fold(0, |o, p| o ^ if p >= k { bit(p - k) } else { (p == r) as u64 });
                assert_eq!(
                    x,
                    if r < k {
                        (y[(i * k + r) / 8] >> (r % 8) & 1) as u64
                    } else {
                        bit(k + i) ^ table[2 * (r - k) + i / 64] >> (i % 64) & 1
                    },
                    "{k} {r} {i}"
                );
            }
        }
        assert!(table.chunks(2).all(|x| (x[0] as u128 | (x[1] as u128) << 64) >> (l - 1) < 2));
        assert!(table.chunks(2048).zip(sums.chunks(2)).all(|(t, s)| t.chunks(2).fold([0, 0], |o, x| [o[0] ^ x[0], o[1] ^ x[1]]) == s));
        true
    }
}
#[test]
fn products_against_plain_code() {
    struct Draw;
    impl Job for Draw {
        type Out = usize;
        fn run<S: Lanes>(self, _: S) -> usize {
            S::DRAW
        }
    }
    for b in here() {
        let (fits, draws) = (|size, crowd, grid| dispatch(b, Product(size, crowd, grid)), dispatch(b, Draw) > 0);
        // first syndromes finds room in its own grid, then it falls back
        for crowd in [[0; 3], [900, 0, 1]] {
            assert!(
                fits([1152, 12, 128], crowd, grid(1152, 12, 128, dispatch(b, Draw) == 1)) == (crowd[0] == 0 || !draws)
                    && fits([1152, 12, 128], crowd, None)
            );
        }
        for size in [
            [64, 2, 9],
            [576, 1, 17],
            [960, 2, 70],
            [1024, 2, 70],
            [1088, 2, 64],
            [1152, 2, 65],
            [1344, 2, 128],
            [2176, 9, 33],
            [3264, 17, 64],
            [3328, 17, 65],
            [6592, 20, 97],
            [12160, 25, 128],
        ] {
            assert!([None, Some([6, 36]), Some([7, 36]), Some([24, 36])][..if draws { 4 } else { 1 }]
                .iter()
                .all(|&grid| fits(size, [0; 3], grid)));
        }
        // more and more columns, until the lines or the lanes are full
        for (t, l, from, step, regs, crowd) in [
            (9, 128, 0, 1, 64, 440..520),
            (9, 128, 1750, 1, 64, 360..550),
            (9, 128, 3, 2, 72, 950..1150),
            (40, 3, 0, 2, 2, 20..120),
            (12, 20, 700, 5, 4, 30..150),
            (2, 60, 0, 1, 4, 1..60),
        ]
        .into_iter()
        .filter(|_| draws)
        {
            let fit: Vec<_> = crowd.map(|c| fits([2304, t, l], [c, from, step], Some([6, regs]))).collect();
            assert!(fit[0] && !fit[fit.len() - 1], "{t} {from}");
        }
    }
}
/// Slot strings in strips.
#[test]
fn slot_strings() {
    struct Strings(usize);
    impl Job for Strings {
        type Out = ();
        fn run<S: Lanes>(self, s: S) {
            let (kw, id, m) = (self.0, [0, 1, 255, 256, 70000, 5, 1 << 19, (1 << 20) - 1], Matrix::new(64 * self.0, &[7; 40], &[9]));
            let (mut kept, rows) = (vec![[0; 8]; m.kept()], id.map(|i| row(i as usize, kw + 2)));
            assert_eq!(
                s.run(|| m.strings(s, kw, s.ld64(&id, 0), &mut kept).map(|x| s.to64(x))),
                [0, 1].map(|q| core::array::from_fn(|r| rows[r][kw + q]))
            );
            for at in (0..kw).step_by(32) {
                let (mut z, to) = ([[3; 136]; 8], kw.min(at + 128));
                m.add(&kept, [8 * at, 8 * to], &mut z);
                assert!(z.iter().zip(&rows).all(|(z, x)| x[at..to].iter().zip(z).all(|(x, z)| x ^ z == 3)));
            }
        }
    }
    here().for_each(|b| [1, 15, 16, 17, 18, 150].into_iter().for_each(|kw| dispatch(b, Strings(kw))))
}
thread_local! {
    /// The first rows of the batches to leave out on this thread, and of those that came up.
    static BATCHES: std::cell::RefCell<Option<(std::ops::Range<usize>, Vec<usize>)>> = const { std::cell::RefCell::new(None) };
}
pub(crate) fn left_out(first: usize) -> bool {
    BATCHES.with_borrow_mut(|b| b.as_mut().is_some_and(|b| (b.1.push(first), b.0.contains(&first)).1))
}
/// Batches of the table that are left out are seen, and the table comes before the matrix.
#[test]
fn faults() {
    struct Faults(usize, usize, usize);
    impl Job for Faults {
        type Out = ();
        fn run<S: Lanes>(self, s: S) {
            let Faults(k, t, l) = self;
            let (mut raw, mut y) = (vec![0; 8 * l * t], vec![0; l * k / 8]);
            xof(&mut raw, 93, &[]);
            let (w, m) = (Drawn::new(s, k, t, &raw).2, Matrix::new(k, &[7; 40], &[9]));
            for (from, n) in [(0, 0), (0, 512), (512, 512), (0, 1024), (1024, 1024), (0, 2048), (2048, 2048), (3584, 512), (0, 4096)] {
                let (mut table, mut sums) = (vec![0; 8192], [0; 4]);
                BATCHES.set(Some((k + from..k + from + n, vec![])));
                syndromes(s, k, l, Memory::BestEffort, 1, &m, &w, &mut y, &mut table, &mut sums).unwrap();
                let (out, seen) = BATCHES.take().unwrap();
                let agree =
                    table.chunks(4096).zip(sums.chunks(2)).all(|(t, s)| t.chunks(2).fold([0, 0], |o, x| [o[0] ^ x[0], o[1] ^ x[1]]) == s);
                assert_eq!(agree, !seen.iter().any(|x| out.contains(x)), "{from} {n}");
                assert!(
                    seen[0] >= k
                        && seen[seen.len() - 1] < k
                        && seen.is_sorted_by_key(|x| *x < k)
                        && (S::DRAW == 0 || l < 128 || seen[1] - seen[0] == 256)
                );
            }
        }
    }
    here().for_each(|b| [Faults(1088, 5, 70), Faults(1152, 12, 128)].into_iter().for_each(|x| dispatch(b, x)))
}
