//! The key's product, by look-ups among columns. A cell is one column of 32 rows, a table is 32 cells in two registers, and a draw fills
//! lanes of a register with cells of a table. The words steer the draws and nothing else.
//!
//! Step 1 keeps the columns in use. The tables lie on a grid 2 x `wide` x any; each line of the grid owns a register, or two in the third direction, and each table is
//! offered to its three lines. The registers of the lines, in pairs, are the kept tables. Step 2 gives word i as many lanes as it has columns in one kept table
//! at most; its lane r adds up its column number r of each. Public outcome: either step lacks room (the test `room_suffices` bounds the chance).
use super::lanes::Lanes;
use super::matrix::{Matrix, BLOCK};
use super::products::{dots, half, Rows};
use super::sample::Words;
use super::{scratch, share};
use crate::sys::Buf;
use crate::{Error, Memory};

type W = [u64; 8];
/// Hash states of 64 rows. Lane r of group g is row 8 r + g, turned left by g bits.
type Set = [[W; 25]; 8];
/// Registers of lines, for the 8 x 32 rows of a batch; blocks hashed before step 2 runs; and pairs of kept tables that it takes at a time.
const RING: usize = 128;
type Ring = [[W; 8]; RING];
const BATCH: usize = 256;
const BLOCKS: usize = 4;
const PAIRS: usize = 8;

/// `wide` and the number of registers of lanes, which is even.
pub(crate) type Grid = [usize; 2];
/// The grid for l words of t places below 2k, if there is one. Where cells are bytes, fewer lanes do.
pub(crate) fn grid(k: usize, t: usize, l: usize, bytes: bool) -> Option<Grid> {
    let [wide, numbers, of_bytes] = match (k, t, l) {
        (63744, 248, 84) => [24, 24, 20],
        (108288, 332, 112) => [24, 30, 26],
        (182272, 428, 126) => [24, 34, 28],
        #[cfg(test)]
        (704, 10, 128) | (1152, 12, 128) => [6, 22, 16],
        #[cfg(test)]
        (1152, 12, 74) => [6, 14, 10],
        _ => return None,
    };
    Some([wide, if bytes { of_bytes } else { numbers }])
}
pub(crate) struct Pass<'a> {
    w: &'a Words,
    l: usize,
    grid: Grid,
    /// Words in a row; each makes two tables and a line of the first direction.
    n: usize,
    /// The cell that each lane takes: for the lines; then, as `nth` gives it, for two kept tables and two registers of lanes, turned by 0, 8, 16, 24 bits; then the last lane of each word.
    cells: Buf<u64>,
    /// The lanes that each draw of step 1 fills.
    masks: Buf<u16>,
    /// Where cells are bytes: the same draws as pairs of byte shuffles.
    bytes: Buf<u8>,
}
/// Numbers of registers in the three directions, and of pairs of kept tables.
pub(crate) fn lines(n: usize, wide: usize) -> [usize; 4] {
    let x = [2 * n.div_ceil(wide), 4 * wide];
    [n, x[0], x[1], (n + x[0] + x[1]).div_ceil(4)]
}
#[inline(always)]
fn counts<S: Lanes>(s: S, m: S::V) -> [S::V; 6] {
    let mut c = [m; 6];
    for (i, low) in [0x5555_5555, 0x3333_3333, 0x0f0f_0f0f, 0x00ff_00ff, 0xffff].into_iter().enumerate() {
        c[i + 1] = s.add32(c[i] & s.splat32(low), s.shr32(c[i], 1 << i) & s.splat32(low));
    }
    c
}
/// In each lane, the place of one number r of m; the top bit tells whether it exists.
#[inline(always)]
fn nth<S: Lanes>(s: S, m: S::V, r: S::V) -> S::V {
    let mut c = counts(s, m);
    let mut o = [s.sub32(r, c[5]) & s.splat32(1 << 31), r];
    macro_rules! half { ($($b:literal)*) => {$(
        let x = s.sub32(o[1], c[$b] & s.splat32((2 << $b) - 1));
        let low = s.bit(x, 31);
        o = [s.sel(low, o[0] | s.splat32(1 << $b), o[0]), s.sel(low, x, o[1])];
        for c in &mut c[..$b] { *c = s.sel(low, s.shr32(*c, 1 << $b), *c) }
    )*}; }
    half!(4 3 2 1 0);
    o[0]
}
/// Entry `at` of the numbers of 32 bits in `a`, by a scan.
#[inline(always)]
fn pick<S: Lanes>(s: S, a: &[W], at: S::V) -> S::V {
    let mut o = s.zero();
    for (i, a) in a.as_chunks::<2>().0.iter().enumerate() {
        let here = s.tops(s.sub32(s.shr32(at, 5) ^ s.splat32(i as u32), s.splat32(1)));
        o = o ^ s.draw_or_zero(here, at, s.ld64(&a[0], 0), s.ld64(&a[1], 0));
    }
    o
}
/// Plans one register, which is number d < 4 for its tables. Each table has its columns in use and its load, the number of them, from the first on, that have no place yet.
/// The level, which is returned, is the least j for which what lies over j fits; that part is placed. Number 2 takes what it can, in order.
#[inline(always)]
fn line<S: Lanes>(
    s: S,
    tables: impl Iterator<Item = usize> + Clone,
    d: usize,
    load: &mut [[u32; 2]],
    cells: &mut W,
    masks: &mut [u16],
) -> u32 {
    let (mut over, mut lane, mut o) = ([s.splat32(16); 2], s.iota(), s.zero());
    for j in tables.clone() {
        for (i, o) in over.iter_mut().enumerate() {
            let x = s.sub32(s.iota(), s.splat32(load[j][1].wrapping_sub(16 * i as u32)));
            *o = s.add32(*o, x & s.bit(x, 31));
        }
    }
    let (level, mut room) = (if d == 2 { 0 } else { s.test(over[0], 31).count_ones() + s.test(over[1], 31).count_ones() }, 16u32);
    for j in tables {
        let less = level.wrapping_sub(load[j][1]);
        let left = room.wrapping_add(less & s.neg(less));
        let less = (left & !s.neg(left)).wrapping_sub(room);
        (load[j][1], room) = (load[j][1].wrapping_add(less), room.wrapping_add(less));
        let next = s.add32(lane, s.splat32(less));
        masks[4 * j + d] = s.test(next ^ lane, 31);
        o = s.sel(s.bit(next ^ lane, 31), o, nth(s, s.splat32(load[j][0]), s.add32(lane, s.splat32(load[j][1]))));
        lane = next;
    }
    s.st64(cells, 0, o);
    level
}
/// Whether a cell lies in four bytes, one in each quarter of its register. The rows are then not turned.
const fn bytes<S: Lanes>() -> bool {
    S::DRAW == 1
}
const fn turn<S: Lanes>(row: usize) -> u32 {
    if bytes::<S>() {
        0
    } else {
        row as u32 % 8
    }
}
/// The shuffles for the two registers of a table, from cells and the lanes to fill.
#[inline(always)]
fn shuffles<S: Lanes>(s: S, x: [(S::V, u16); 2], o: &mut [u8; 32]) {
    for (o, (cell, m)) in o.chunks_exact_mut(16).zip(x) {
        o.iter_mut().zip(s.to32(s.blend(m, s.splat32(128), cell))).for_each(|(o, x)| *o = x as u8);
    }
}
/// Working memory of a thread.
struct Room<'a> {
    sets: &'a mut [Set],
    ring: &'a mut Ring,
    /// For each set, the open lines of the second and third direction.
    open: &'a mut [W],
    lanes: &'a mut [[W; 16]],
    more: &'a mut [W],
    /// Sums of rows, in eight lanes.
    all: &'a mut [W],
}
impl<'a> Pass<'a> {
    fn size(&self) -> usize {
        8 * (800 + 8 * RING + 16 + 32 * self.grid[0] + 9 * self.grid[1] + 136 + self.n)
    }
    fn room<'b>(&self, x: &'b mut [u64]) -> Room<'b> {
        let (sets, x) = x.as_chunks_mut().0.split_at_mut(800);
        let (ring, x) = x.split_at_mut(8 * RING);
        let (open, x) = x.split_at_mut(16 + 32 * self.grid[0]);
        let (lanes, x) = x.split_at_mut(8 * self.grid[1]);
        let (more, all) = x.split_at_mut(128 + self.grid[1]);
        Room {
            sets: sets.as_chunks_mut().0.as_chunks_mut().0,
            ring: ring.as_chunks_mut().0.try_into().unwrap(),
            open,
            lanes: lanes.as_chunks_mut().0,
            more,
            all,
        }
    }
    /// The plan for l words, or nothing if room is lacking.
    pub(crate) fn new<S: Lanes>(s: S, k: usize, l: usize, grid: Grid, mem: Memory, w: &'a Words) -> Result<Option<Self>, Error> {
        let ([n, second, third, pairs], [wide, regs]) = (lines(k / 64, grid[0]), grid);
        assert!(regs % 2 == 0 && (6..=24).contains(&wide) && l <= 128);
        let draws = pairs.next_multiple_of(PAIRS) * regs / 2;
        let mut p = Pass {
            w,
            l,
            grid,
            n,
            cells: scratch(8 * (n + second + 2 + third + draws * !bytes::<S>() as usize + 8), mem)?,
            masks: scratch(8 * n, mem)?,
            bytes: scratch(if bytes::<S>() { 32 * (8 * n + 4 * draws) } else { 0 }, mem)?,
        };
        let (mut load, mut hits, mut room) =
            (scratch::<u32>(4 * n + 128, mem)?, scratch::<u64>(128 * pairs, mem)?, scratch::<u64>(p.size(), mem)?);
        let full = s.run(
            #[inline(always)]
            || {
                let ((load, most), cells, mut full) = (load.split_at_mut(4 * n), p.cells.as_chunks_mut().0, 0);
                let load = load.as_chunks_mut().0;
                for (c, load) in load.as_chunks_mut::<2>().0.iter_mut().enumerate() {
                    let (used, mut x) = ((0..l).fold(0, |x, i| x | w.hi(i)[c]), [s.zero(); 8]);
                    x[0] = s.splat64(used);
                    for (load, x) in load.iter_mut().zip(s.cells(x).as_chunks::<4>().0) {
                        let used = s.test(x[0], 0) as u32 | (s.test(x[1], 0) as u32) << 16;
                        *load = [used, used.count_ones()];
                    }
                }
                for j in 0..n {
                    line(s, 2 * j..2 * j + 2, 0, load, &mut cells[j], &mut p.masks);
                }
                for j in 0..second {
                    line(s, (j / 2 * wide..n.min((j / 2 + 1) * wide)).map(|c| 2 * c + j % 2), 1, load, &mut cells[n + j], &mut p.masks);
                }
                for j in 0..third {
                    full |= line(s, (j / 2..2 * n).step_by(2 * wide), 2 + j % 2, load, &mut cells[n + second + 2 + j], &mut p.masks);
                }
                for (j, (o, &m)) in p.bytes.as_chunks_mut().0.iter_mut().zip(&p.masks[..8 * n]).enumerate() {
                    let x = s
                        .ld64(&cells[[j / 8, n + j / (8 * wide) * 2 + j / 4 % 2, n + second + j / 4 * 2 % third + j % 4][2.min(j % 4)]], 0);
                    shuffles(s, [(x, m & !s.test(x, 4)), (x, m & s.test(x, 4))], o);
                }
                // The words go through step 1 as rows. Bit c of number i of `hits[j]` tells whether word i has cell c of kept table j.
                let (hits, mut room) = (hits.as_chunks_mut::<8>().0.as_chunks_mut::<8>().0, p.room(&mut room));
                let feed = |e: usize, b: usize, a: &mut Set| {
                    for (i, c) in (64 * e..l.min(64 * e + 64)).flat_map(|i| (0..BLOCK).map(move |c| (i, c))) {
                        a[i % 8][c][i / 8 % 8] = w.hi(i).get(BLOCK * b + c).map_or(0, |x| x.rotate_left(turn::<S>(i)));
                    }
                };
                p.run::<S, false>(s, [2, n.div_ceil(BLOCK)], &mut room, feed, |from, q, _| {
                    for (x, q) in (4 * from..n + second + third).zip(q) {
                        for i in 0..l {
                            hits[x / 2][i / 16][i / 2 % 8] |=
                                (s.test(s.tall(s.ld64(&q[i / 32], 0)), i as u32 % 32) as u64) << (x % 2 * 16 + i % 2 * 32);
                        }
                    }
                });
                for (i, most) in most.chunks_exact_mut(16).enumerate() {
                    let mut o = s.splat32(1);
                    for h in &*hits {
                        let x = counts(s, s.ld64(&h[i], 0));
                        for x in if bytes::<S>() { [x[4] & s.splat32(31), s.shr32(x[4], 16)] } else { [x[5]; 2] } {
                            o = s.sel(s.bit(s.sub32(o, x), 31), o, x);
                        }
                    }
                    s.st32(most, 0, o);
                }
                let ((cells, ends), mut sum) =
                    (p.cells.as_chunks_mut::<8>().0[n + second + 2 + third..].split_last_chunk_mut::<8>().unwrap(), !0u32);
                for a in 0..regs {
                    let (mut word, lane) = (s.zero(), s.add32(s.iota(), s.splat32(16 * a as u32)));
                    let (mut rank, mut end) = (lane, s.splat32(!0));
                    for &x in &most[..l] {
                        end = s.add32(end, s.splat32(x));
                        let past = s.bit(s.sub32(end, lane), 31);
                        (word, rank) = (s.sub32(word, past), s.sub32(rank, past & s.splat32(x)));
                    }
                    for (j, h) in hits.iter().enumerate() {
                        let (at, b, h) = (
                            (j / (2 * PAIRS) * regs / 2 + a / 2) * PAIRS + j / 2 % PAIRS,
                            a % 2 * 2 + j % 2,
                            pick(s, &h[..l.div_ceil(32) * 2], word),
                        );
                        if bytes::<S>() {
                            let x = [nth(s, h & s.splat32(0xffff), rank), nth(s, s.shr32(h, 16), rank)];
                            shuffles(s, [(x[0], s.tops(x[0])), (x[1], s.tops(x[1]))], &mut p.bytes.as_chunks_mut().0[8 * n + 4 * at + b]);
                            continue;
                        }
                        let (x, b) = (nth(s, h, rank), 8 * b as u32);
                        let x = s.ld64(&cells[at], 0) | s.shl64(x, b) | s.shr64(x, 64 - b);
                        s.st64(&mut cells[at], 0, x);
                    }
                }
                for i in 0..l {
                    sum = sum.wrapping_add(most[i]);
                    ends[i / 16][i / 2 % 8] |= (sum as u64) << (i % 2 * 32);
                }
                s.neg(full.wrapping_neg() | (16 * regs as u32 - 1).wrapping_sub(sum))
            },
        );
        Ok((full == 0).then_some(p))
    }
    /// Step 1 for words `from..to` of the rows, which start set e. Lines that close go to the ring from place x on; gives the next place.
    /// With SUM, the words of the 8 groups are added to `all`.
    #[inline(always)]
    fn keep<S: Lanes, const SUM: bool>(
        &self,
        s: S,
        a: &Set,
        [from, to, e, mut x]: [usize; 4],
        open: &mut [W],
        ring: &mut Ring,
        all: &mut [W],
    ) -> usize {
        let (wide, (near, far), mut second) = (self.grid[0], open.split_first_chunk_mut::<4>().unwrap(), [s.zero(); 4]);
        let (first, next) = self.cells.as_chunks::<8>().0.split_at(self.n + 2);
        let (far, mut u, mut next) = (far.as_chunks_mut::<8>().0, from % wide, next.as_chunks::<2>().0[from / wide..].iter());
        assert!(to - from <= BLOCK && e < 4);
        for i in 0..4 {
            second[i] = s.ld64(&near[i], 0);
        }
        for (i, (first, m)) in first[from..to].iter().zip(&self.masks.as_chunks::<8>().0[from..]).enumerate() {
            let (far, mut o, mut own) = (&mut far[u], [s.zero(); 8], [s.ld64(first, 0); 2]);
            for g in 0..8 {
                o[g] = s.ld64(&a[g][i], 0);
            }
            if SUM {
                let all = &mut all[from + i];
                let y = s.xor3(s.xor3(s.ld64(all, 0), o[0], s.rol64::<63>(o[1])), s.rol64::<62>(o[2]), s.rol64::<61>(o[3]));
                s.st64(all, 0, s.xor3(s.xor3(y, s.rol64::<60>(o[4]), s.rol64::<59>(o[5])), s.rol64::<58>(o[6]), s.rol64::<57>(o[7])));
            }
            o = s.cells(o);
            // table j / 2, rows from 32 (j mod 2) on
            for j in 0..4 {
                let (a, b, m) = (o[2 * j], o[2 * j + 1], &m[j / 2 * 4..]);
                own[j % 2] = s.draw(m[0], own[j % 2], a, b);
                second[j] = s.draw(m[1], second[j], a, b);
                for r in 0..2 {
                    let far = &mut far[j / 2 * 4 + 2 * r + j % 2];
                    let y = s.draw(m[2 + r], s.ld64(far, 0), a, b);
                    s.st64(far, 0, y);
                }
            }
            s.st64(&mut ring[x % RING][2 * e], 0, own[0]);
            s.st64(&mut ring[x % RING][2 * e + 1], 0, own[1]);
            (x, u) = (x + 1, u + 1);
            if u == wide || from + i + 1 == self.n {
                let next = next.next().unwrap();
                for i in 0..4 {
                    s.st64(&mut ring[(x + i / 2) % RING][2 * e + i % 2], 0, second[i]);
                    second[i] = s.ld64(&next[i / 2], 0);
                }
                (x, u) = (x + 2, 0);
            }
        }
        for i in 0..4 {
            s.st64(&mut near[i], 0, second[i]);
        }
        x
    }
    /// `keep` and `deal` where cells are bytes. Here each register of a kept table counts as a table.
    #[inline(always)]
    fn keep_bytes<S: Lanes, const SUM: bool>(
        &self,
        s: S,
        a: &Set,
        [from, to, e, mut x]: [usize; 4],
        open: &mut [W],
        ring: &mut Ring,
        all: &mut [W],
    ) -> usize {
        let (wide, (near, far)) = (self.grid[0], open.split_first_chunk_mut::<4>().unwrap());
        let (far, mut u) = (far.as_chunks_mut::<8>().0, from % wide);
        assert!(to - from <= BLOCK && e < 4);
        for (i, by) in self.bytes.as_chunks::<16>().0.as_chunks::<16>().0[from..to].iter().enumerate() {
            let far = &mut far[u];
            for h in 0..2 {
                let (o, mut own) = (s.byte_cells(a, i, h), s.zero());
                for j in 0..2 {
                    macro_rules! draw {
                        ($x:expr, $d:literal) => {
                            s.shuffle(s.shuffle($x, o[2 * j], &by[8 * j + 2 * $d]), o[2 * j + 1], &by[8 * j + 2 * $d + 1])
                        };
                    }
                    own = draw!(own, 0);
                    let y = [
                        draw!(s.ld64(&near[2 * j + h], 0), 1),
                        draw!(s.ld64(&far[4 * j + h], 0), 2),
                        draw!(s.ld64(&far[4 * j + 2 + h], 0), 3),
                    ];
                    s.st64(&mut near[2 * j + h], 0, y[0]);
                    s.st64(&mut far[4 * j + h], 0, y[1]);
                    s.st64(&mut far[4 * j + 2 + h], 0, y[2]);
                }
                s.st64(&mut ring[x % RING][2 * e + h], 0, own);
            }
            if SUM {
                let mut y = s.ld64(&all[from + i], 0);
                for a in a {
                    y = y ^ s.ld64(&a[i], 0)
                }
                s.st64(&mut all[from + i], 0, y);
            }
            (x, u) = (x + 1, u + 1);
            if u == wide || from + i + 1 == self.n {
                for i in 0..4 {
                    ring[(x + i / 2) % RING][2 * e + i % 2] = core::mem::take(&mut near[i]);
                }
                (x, u) = (x + 2, 0);
            }
        }
        x
    }
    #[inline(always)]
    fn deal_bytes<S: Lanes>(&self, s: S, from: usize, q: &[[W; 8]], lanes: &mut [[W; 16]]) {
        let by = self.bytes.as_chunks::<16>().0[16 * self.n..].as_chunks::<8>().0[from * lanes.len()..].as_chunks::<PAIRS>().0;
        for (lanes, by) in lanes.iter_mut().zip(by) {
            for g in [0, 2, 4, 6] {
                let mut a = [s.ld64(&lanes[g], 0), s.ld64(&lanes[g + 1], 0), s.ld64(&lanes[g + 8], 0), s.ld64(&lanes[g + 9], 0)];
                for (q, by) in q.as_chunks::<4>().0.iter().zip(by) {
                    macro_rules! add { ($($j:literal)*) => {$(
                        let (x, y) = (s.ld64(&q[$j][g], 0), s.ld64(&q[$j][g + 1], 0));
                        a = [s.shuffle(a[0], x, &by[$j]), s.shuffle(a[1], y, &by[$j]), s.shuffle(a[2], x, &by[4 + $j]), s.shuffle(a[3], y, &by[4 + $j])];
                    )*}; }
                    add!(0 1 2 3);
                }
                for i in 0..4 {
                    s.st64(&mut lanes[g + i % 2 + i / 2 * 8], 0, a[i]);
                }
            }
        }
    }
    /// Step 2 for the pairs of kept tables in `q`, from number `from` on.
    #[inline(always)]
    fn deal<S: Lanes>(&self, s: S, from: usize, q: &[[W; 8]], lanes: &mut [[W; 16]]) {
        let [n, second, third, _] = lines(self.n, self.grid[0]);
        for (lanes, cells) in
            lanes.iter_mut().zip(self.cells.as_chunks::<8>().0[n + second + 2 + third + from * self.grid[1] / 2..].as_chunks::<PAIRS>().0)
        {
            macro_rules! halves { ($($g:literal)*) => {
                let mut a = [$([s.ld64(&lanes[$g], 0), s.ld64(&lanes[8 + $g], 0)]),*];
                for (q, c) in q.as_chunks::<4>().0.iter().zip(cells) {
                    let c = s.ld64(c, 0);
                    let c = [c, s.rol64::<56>(c), s.rol64::<48>(c), s.rol64::<40>(c)];
                    let m = [s.tops(c[0]), s.tops(c[1]), s.tops(c[2]), s.tops(c[3])];
                    $(
                        let t = [s.ld64(&q[0][$g], 0), s.ld64(&q[1][$g], 0), s.ld64(&q[2][$g], 0), s.ld64(&q[3][$g], 0)];
                        a[$g][0] = s.xor3(a[$g][0], s.draw_or_zero(m[0], c[0], t[0], t[1]), s.draw_or_zero(m[1], c[1], t[2], t[3]));
                        a[$g][1] = s.xor3(a[$g][1], s.draw_or_zero(m[2], c[2], t[0], t[1]), s.draw_or_zero(m[3], c[3], t[2], t[3]));
                    )*
                }
                $(
                    s.st64(&mut lanes[$g], 0, a[$g][0]);
                    s.st64(&mut lanes[8 + $g], 0, a[$g][1]);
                )*
            }; }
            halves!(0 1 2 3 4 5 6 7);
        }
    }
    /// Step 1 for whole rows: `feed` puts block b into set e, and `take` gets the kept tables.
    #[inline(always)]
    fn run<S: Lanes, const SUM: bool>(
        &self,
        s: S,
        [sets, blocks]: [usize; 2],
        r: &mut Room,
        mut feed: impl FnMut(usize, usize, &mut Set),
        mut take: impl FnMut(usize, &[[W; 8]], &mut [[W; 16]]),
    ) {
        let ([n, second, third, pairs], cells, size) = (lines(self.n, self.grid[0]), self.cells.as_chunks().0, r.open.len() / 4);
        for (i, o) in r.open.iter_mut().enumerate() {
            *o = if bytes::<S>() { [0; 8] } else { cells[n + i % size / 2 + if i % size < 4 { 0 } else { second }] };
        }
        let (mut done, mut x) = (0, 0);
        for from in (0..blocks + BLOCKS).step_by(BLOCKS) {
            let start = x;
            for (e, (a, open)) in r.sets[..sets].iter_mut().zip(r.open.chunks_exact_mut(size)).enumerate() {
                x = start;
                for b in from..blocks.min(from + BLOCKS) {
                    feed(e, b, a);
                    let at = [n.min(b * BLOCK), n.min((b + 1) * BLOCK), e, x];
                    x = s.run(
                        #[inline(always)]
                        || {
                            if bytes::<S>() {
                                self.keep_bytes::<S, SUM>(s, a, at, open, r.ring, r.all)
                            } else {
                                self.keep::<S, SUM>(s, a, at, open, r.ring, r.all)
                            }
                        },
                    );
                }
                for (i, o) in open[4..].iter().enumerate().filter(|_| from >= blocks) {
                    (r.ring[(start + i / 2) % RING][2 * e + i % 2], x) = (*o, start + third);
                }
            }
            assert!(x - 4 * done <= RING);
            while done < pairs && (4 * (done + PAIRS) <= x || from >= blocks) {
                take(done, &r.ring[4 * done % RING..][..4 * PAIRS.min(pairs - done)], r.lanes);
                done += PAIRS;
            }
        }
    }
    /// The products of the rows from `first` on: number i of `more[8 h ..]` is for word i and rows 32 h to 32 h + 31. With SUM, the two words after the
    /// first k bits of the rows go to `more[64 ..]`, turned.
    #[inline(always)]
    fn batch<S: Lanes, const SUM: bool>(&self, s: S, m: &Matrix, first: usize, sets: usize, r: &mut Room) {
        let (kw, more) = (self.n, core::mem::take(&mut r.more));
        let (out, rest) = more.split_at_mut(64);
        for (n, a) in r.sets.as_flattened_mut().iter_mut().enumerate() {
            let (g, id) = (turn::<S>(n), s.ld64(&[0, 8, 16, 24, 32, 40, 48, 56], 0) | s.splat64((first + n / 8 * 64 + n % 8) as u64));
            for (a, x) in a.iter_mut().zip(m.rows(s, id)) {
                s.st64(a, 0, s.shl64(x, g) | s.shr64(x, 64 - g));
            }
        }
        r.lanes.as_flattened_mut().fill([0; 8]);
        let feed = |e: usize, b: usize, a: &mut Set| {
            for (g, a) in a.iter_mut().enumerate() {
                s.keccak8_turned(a, turn::<S>(g) as usize);
                for q in 0..2 {
                    if SUM && (kw + q) / BLOCK == b {
                        rest[16 * e + 8 * q + g] = a[(kw + q) % BLOCK];
                    }
                }
            }
        };
        self.run::<S, SUM>(s, [sets, (kw + 2 * SUM as usize).div_ceil(BLOCK)], r, feed, |from, q, lanes| {
            s.run(
                #[inline(always)]
                || if bytes::<S>() { self.deal_bytes(s, from, q, lanes) } else { self.deal(s, from, q, lanes) },
            )
        });
        // sums of the lanes from the first on, and their differences at the ends of the words
        let (lanes, ends, sums) = (r.lanes.as_flattened(), self.cells.as_chunks::<8>().0.last_chunk::<8>().unwrap(), &mut rest[64..]);
        for (h, out) in out.chunks_exact_mut(8).enumerate() {
            let (z, mut c) = (s.zero(), s.zero());
            for (o, x) in sums.iter_mut().zip(lanes[h..].iter().step_by(8)) {
                let mut x = s.tall(s.ld64(x, 0)) ^ s.slide::<15>(c, z);
                x = x ^ s.slide::<15>(z, x);
                x = x ^ s.slide::<14>(z, x);
                x = x ^ s.slide::<12>(z, x);
                c = x ^ s.slide::<8>(z, x);
                s.st64(o, 0, c);
            }
            c = z;
            for (o, end) in out.iter_mut().zip(&ends[..self.l.div_ceil(16)]) {
                let x = pick(s, sums, s.ld64(end, 0));
                s.st64(o, 0, x ^ s.slide::<15>(c, x));
                c = x;
            }
        }
        r.more = more;
    }
    /// As `products::syndromes`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn products<S: Lanes>(
        &self,
        s: S,
        mem: Memory,
        threads: usize,
        m: &Matrix,
        y: &mut [u8],
        table: &mut [u64],
        sums: &mut [u64],
    ) -> Result<(), Error> {
        let (l, w, kw, tall) = (self.l, self.w, self.n, table.len().checked_div(sums.len()).unwrap_or(1));
        let (mut room, mut rows) = (scratch::<u64>(self.size() * threads, mem)?, vec![[0; 8]; kw * sums.len() / 2]); // the sums of rows are public
        let mut rooms: Vec<_> = room.chunks_mut(self.size()).map(|x| self.room(x)).collect();
        assert!(table.is_empty() || tall % BATCH == 0 && tall < 64 * BATCH);
        // a batch of the table that is left out leaves a mark of its own
        let sums = sums.as_chunks_mut().0;
        sums.fill([(1 << (tall / BATCH)) - 1, 0]);
        let mut y: Vec<_> = y.as_chunks_mut::<8>().0.chunks_exact_mut(kw).map(|y| y.chunks_mut(8)).collect();
        let y = (0..kw).step_by(8).map(move |c| (c, y.iter_mut().filter_map(|y| y.next()).collect(), None));
        let table = table.as_chunks_mut::<2>().0.chunks_exact_mut(tall).zip(&mut *sums).zip(rows.chunks_exact_mut(kw));
        // the table comes first, so a lasting fault in the plan reaches y too
        share(&mut rooms, table.enumerate().map(|(j, x)| (kw + j * tall / 64, vec![], Some(x))).chain(y), |r, (from, mut y, table)| {
            s.run(
                #[inline(always)]
                || {
                    for c in (0..y.first().map_or(0, |y| y.len())).step_by(4) {
                        #[cfg(test)]
                        crate::tests::gather::left_out(64 * (from + c));
                        self.batch::<S, false>(s, m, 64 * (from + c), 4.min(y[0].len() - c), r);
                        for (i, y) in y.iter_mut().enumerate() {
                            for ((y, u), x) in y[c..].iter_mut().zip(&w.lo(i)[from + c..]).zip(r.more[..64].as_chunks::<16>().0) {
                                let half = |h: usize| (x[8 * h + i / 16][i / 2 % 8] >> (i % 2 * 32)) as u32 as u64;
                                *y = (u ^ half(0) ^ half(1) << 32).to_le_bytes();
                            }
                        }
                    }
                    let Some(((table, sum), row)) = table else { return };
                    for (b, table) in table.chunks_exact_mut(BATCH).enumerate() {
                        #[cfg(test)]
                        if crate::tests::gather::left_out(64 * from + b * BATCH) {
                            continue;
                        }
                        self.batch::<S, true>(s, m, 64 * from + b * BATCH, 4, r);
                        sum[0] ^= 1 << b;
                        for (n, o) in table.iter_mut().enumerate() {
                            for q in 0..2 {
                                let (mut x, cut) = (0, (!0u128 >> (128 - l) >> (64 * q)) as u64);
                                for i in 0..4 {
                                    x |= (s.test(s.ld64(&r.more[n / 32 * 8 + 4 * q + i], 0), n as u32 % 32) as u64) << (16 * i);
                                }
                                let rest = r.more[64 + n / 64 * 16 + 8 * q + n % 8][n / 8 % 8].rotate_right(turn::<S>(n)) & cut;
                                (o[q], sum[q]) = (x & cut ^ rest, sum[q] ^ rest);
                            }
                        }
                    }
                    for (o, x) in row.chunks_mut(8).zip(r.all.as_chunks_mut::<8>().0) {
                        let mut y = [s.zero(); 8];
                        y.iter_mut().zip(x).for_each(|(y, x)| *y = s.ld64(&core::mem::take(x), 0));
                        o.iter_mut().zip(s.to64(s.fold8(&y))).for_each(|(o, x)| *o = x.to_le_bytes());
                    }
                },
            )
        });
        drop(rooms);
        drop(room);
        if !sums.is_empty() {
            dots(s, mem, threads, 8 * kw, l, half(w.bits(), l, 1), Rows { bytes: rows.as_flattened(), pitch: 8 * kw }, sums)?;
        }
        Ok(())
    }
}
