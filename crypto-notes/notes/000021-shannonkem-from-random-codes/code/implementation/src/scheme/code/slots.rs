//! The inner code. The number r of a row, made of the two symbols times their multipliers, picks a slot in each column by a fixed
//! linear map, and its distance is the sum of those of the slots. All addresses are fixed.
use super::*;
use crate::sys::anew;

/// The slot of the number r, which may be secret, in column c of a row.
#[inline(always)]
pub(crate) fn slot<S: Lanes>(s: S, r: u32, c: usize) -> u32 {
    let times = |a: u32| (0..3).rev().fold(0, |o: u32, j| o << 1 ^ 0x11b & s.neg(o << 24) ^ a * ((c as u32 + 1) >> j & 1));
    r & 255 ^ times(r >> 8 & 255 ^ times(r >> 16))
}
/// Entry a gets entry a + by, through masked swaps.
#[inline(always)]
pub(super) fn shift<S: Lanes>(s: S, d: &mut [u8], by: u32) {
    let (d, mask) = (d.as_chunks_mut::<8>().0, |b: usize| s.neg(by << (31 - b)) as i32 as u64);
    for (b, low) in [0x00ff_00ff_00ff_00ff, 0x0000_ffff_0000_ffff, 0xffff_ffff].into_iter().enumerate() {
        let m = low & mask(b);
        for d in d.iter_mut() {
            let x = u64::from_le_bytes(*d);
            let t = (x >> (8 << b) ^ x) & m;
            *d = (x ^ t ^ t << (8 << b)).to_le_bytes();
        }
    }
    for b in 0..d.len().ilog2() as usize {
        let m = mask(b + 3);
        for (x, y) in d.chunks_exact_mut(2 << b).map(|d| d.split_at_mut(1 << b)) {
            for (x, y) in x.iter_mut().zip(y) {
                let (a, c) = (u64::from_le_bytes(*x), u64::from_le_bytes(*y));
                (*x, *y) = ((a ^ (a ^ c) & m).to_le_bytes(), (c ^ (a ^ c) & m).to_le_bytes());
            }
        }
    }
}
/// Numbers of working room: what 'spread' needs, a register for each slot of a row and for each upper symbol, and tables of pairs.
pub(crate) fn room(n: usize, upper: bool) -> usize {
    (6 * n + 2 << SLOT) + if upper { (5 * n << SLOT) + BLOCK } else { 0 }
}
const BLOCK: usize = 1024;
/// Register a of a column, in lane x of 16 bits: the distance of slot a plus the slot of 2^from x; x counts the low halves first.
/// The bits of a are rolled right by 'roll' to give its place.
#[inline(always)]
fn spread<S: Lanes>(s: S, d: &[u8], from: usize, roll: usize, tab: &mut [u32], short: &mut [u32]) {
    let (r, n, rolled) = (s.reg(), S::Reg::N, |a: usize| (a as u8).rotate_right(roll as u32) as usize);
    for (c, (d, tab)) in d.chunks_exact(256).zip(tab.chunks_exact_mut(n << SLOT)).enumerate() {
        let step = |x: usize| slot(s, (x << from) as u32, c) as usize;
        let (first, x, top): (_, [_; 16], _) = (step(n), from_fn(step), n - 1 << step(1).ilog2());
        // one number for each slot; then a register for each a without the bits of 'top', which serves n slots
        let ((one, some), d) = (short.split_at_mut(d.len()), d.as_chunks::<8>().0);
        for (a, o) in one.as_chunks_mut::<8>().0.iter_mut().enumerate() {
            for i in 0..8 {
                o[i] = d[a][i] as u32 | (d[a ^ first / 8][i] as u32) << 16;
            }
        }
        let from = core::iter::successors(Some(0), |a| Some((a | top) + 1 & !top));
        for (a, o) in from.clone().zip(some.chunks_exact_mut(n)) {
            o.iter_mut().zip(x).for_each(|(o, x)| *o = one[a ^ x]);
        }
        let x = x.map(|x| rolled(x) * n);
        for (a, v) in from.zip(some.chunks_exact(n)) {
            let (a, v) = (rolled(a) * n, r.ld(v, 0));
            for i in 0..n {
                r.st(tab, a ^ x[i], r.cross(v, i));
            }
        }
    }
}
macro_rules! each { ($i:ident => $e:expr) => { each!($i, $e, 0 1 2 3) }; ($i:ident, $e:expr, $($x:literal)*) => {$( let $i = $x; $e; )*}; }
macro_rules! run {
    ($s:ident, $e:expr) => {
        $s.run(
            #[inline(always)]
            || $e,
        )
    };
}
const TILE: usize = 128;
/// Lowers register w of 'best' to the least a[s] + b[s + from + w] + c[s + 2 w] over s < TILE, for eight w at a time; sums of numbers are XORs.
#[inline(always)]
fn pairs<R: Reg>(r: R, t: [&[[u32; BLOCK]; 2]; 3], from: usize, best: &mut [u32]) {
    let n = R::N;
    for (w, best) in (0..).step_by(8).zip(best.chunks_exact_mut(8 * n)) {
        let mut m = [r.all(0); 8];
        each!(j => (m[j], m[j + 4]) = (r.ld(best, j * n), r.ld(best, (j + 4) * n)));
        for s in (0..TILE).step_by(16) {
            let part = |t: usize, x: usize, by: usize| (t, (s ^ x) % TILE / by * by * n);
            let mut t = [part(0, 0, 16), part(1, from ^ w, 8), part(1, from ^ w ^ 8, 8), part(2, 2 * w, 16)]
                .map(|(i, at)| &t[i].as_flattened()[at..][..if i == 1 { 8 * n } else { 16 * n }]);
            // Four sums in a row share a register of c, or of b if registers are few. 'anew' keeps what does not fit from being held.
            each!(g => { each!(x, { each!(y => { each!(l => {
                let (i, j) = if n == 16 { (g / 2 * 8 + (4 * x ^ y ^ 2 * l), g % 2 * 4 + l) } else { (4 * g + l, 4 * x ^ y ^ l) };
                m[j] = r.min16(m[j], r.add(r.add(r.ld(t[0], i * n), r.ld(t[1 + i / 8], (i ^ j) % 8 * n)), r.ld(t[3], (i ^ 2 * j) * n)));
            });
            if n == 8 || (g, x, y) == (1, 1, 3) { t = [t[0], anew(t[1]), anew(t[2]), anew(t[3])] } }); }, 0 1); });
        }
        each!(j => (r.st(best, j * n, m[j]), r.st(best, (j + 4) * n, m[j + 4])));
    }
}
/// Byte e of 'out', which must be zero: the upper score, less its lower bound, of the symbol whose multiple is e. The work can be cut in 1, 2 or 4 parts; then the score is the least that a part gives.
/// Six columns, of which the last may be empty. With e = c1 + 7 c2 the slot at y is c0 + y e + c2 y (y + 7), and y (y + 7) is 10, 12, 6 at both
/// points of the pairs 2 5, 4 3, 1 6. Lanes are low bits of e; the tables of pairs are numbered by (c0 + 10 c2) / 6.
pub(crate) fn upper_scores<S: Lanes>(s: S, p: &MessageCode, d: &[u8], [part, of]: [usize; 2], room: &mut [u32], out: &mut [u32]) {
    let (n, by, (short, room)) = (S::Reg::N, |x: usize, y: usize| slot(s, (x as u32) << SLOT, y - 1) as usize, room.split_at_mut(512));
    let (tab, rest) = room.split_at_mut(6 * n << SLOT);
    let (pair, best) = rest.split_at_mut((4 * n << SLOT) + BLOCK);
    let six: [_; 256] = from_fn(|a| by(a, 6));
    best.fill(0x7fff_7fff);
    tab[p.cols * n << SLOT..].fill(0);
    run!(s, spread(s, d, SLOT, 0, tab, short));
    run!(
        s,
        for e in (part * 256 / of..(part + 1) * 256 / of).step_by(2 * n) {
            let r = s.reg();
            // the last table serves c2 >= 128, where 2 c2 is reduced
            for (i, (y, less)) in [(2, 0), (4, 0), (1, 0), (1, 27)].into_iter().enumerate() {
                let [x, z] = [y, y ^ 7].map(|y| (y - 1) << SLOT | by(e, y));
                for (a, six) in six.iter().enumerate() {
                    r.st(pair, (i << SLOT | a ^ less) * n, r.add(r.ld(tab, (x ^ six) * n), r.ld(tab, (z ^ six) * n)));
                }
            }
            let pair = pair.as_chunks::<BLOCK>().0;
            for (w, best) in (0..).step_by(TILE / 2).zip(best.chunks_mut(TILE / 2 * n)) {
                for s in [0, TILE] {
                    let t = [s, 256 | s ^ w, (2 + w / 128) << SLOT | s ^ 2 * w % 256]
                        .map(|a| pair[a / TILE * TILE * n / BLOCK..].first_chunk().unwrap());
                    pairs(r, t, w % TILE, best)
                }
            }
        }
    );
    run!(
        s,
        for (e, x) in best.chunks_exact_mut(n).enumerate() {
            let (r, mut v) = (s.reg(), s.reg().ld(x, 0));
            for j in 0..n.ilog2() {
                v = r.min16(v, r.turn(v, 1 << j));
            }
            let v = r.min16(r.min16(v, r.shr(v, 16)), r.all(p.clip));
            r.st(x, 0, r.sub(v, r.min16(v, r.all(p.per as u32 / 8))));
            out[e / 4] |= x[0] << (e % 4 * 8);
        }
    )
}
/// The key of a symbol is its lower score, then the name of its multiple e, which is 'first[e mod n]' plus 'name' of the rest. 'keys' gets the least key of
/// each group of e that differ in the g bits after those of e mod n only, in some order, and 'table' the distances.
#[inline(always)]
pub(super) fn lower_keys<S: Lanes>(
    s: S,
    p: &MessageCode,
    d: &[u8],
    g: usize,
    first: &[u32],
    name: impl Fn(usize) -> u32,
    [room, keys, table]: [&mut [u32]; 3],
) {
    let (r, n, (short, tab), mut at) = (s.reg(), S::Reg::N, room.split_at_mut(512), [0; 6]);
    let lanes = n.ilog2() as usize + 1;
    // the low bits of c1 come last, as they lead to other parts of the tables
    let (early, late) = (SLOT.max(lanes + g - 1), SLOT + lanes);
    let bits: Vec<usize> =
        (lanes..early).chain(late..16).chain(early..late).scan(0, |all, b| Some(*all |= 1 << b).map(|_| *all)).chain([0]).collect();
    let turn: Vec<_> = bits.iter().map(|x| name(*x)).collect();
    let step: Vec<[_; 6]> =
        bits[2..].iter().map(|x| from_fn(|c| (slot(s, (x & !bits[1]) as u32, c) as u8).rotate_right(lanes as u32) as usize)).collect();
    let (odd, mut name, mut least) = (r.all(name(n)), r.ld(first, 0), r.all(!0 >> 1));
    spread(s, d, 0, lanes, tab, short);
    for i in 0..1usize << (14 - lanes) {
        let mut x = [r.all(0); 4];
        for ((at, step), tab) in at.iter_mut().zip(step[i.trailing_ones() as usize]).zip(tab.chunks_exact(n << SLOT)).take(p.cols) {
            let tab = &tab[*at / 4 * 4 * n..][..4 * n];
            each!(k => x[k] = r.add(x[k], r.ld(tab, (*at ^ k) % 4 * n)));
            *at ^= step;
        }
        each!(k => {
            let (even, odd) = (r.shl(x[k], 16) | name, r.xor_and(name ^ odd, x[k], r.all(0xffff_0000)));
            name = name ^ r.all(turn[(4 * i + k).trailing_ones() as usize]);
            least = r.order(least, r.order(even, odd).0).0;
        });
        if (8 * i + 8) % (1 << g) == 0 {
            r.st(keys, (8 * i >> g) * n, least);
            least = r.all(!0 >> 1);
        }
    }
    table.iter_mut().zip(d.as_chunks().0).for_each(|(t, d)| *t = u32::from_le_bytes(*d));
}
