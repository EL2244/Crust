//! The products with secret vectors: inner products, the recipient's syndromes, and the sender's.
use super::gather::{grid, Pass};
use super::lanes::Lanes;
use super::matrix::{Matrix, Tile, PITCH};
use super::reg::Reg;
use super::route::{apply, plan, stages, PAD};
use super::sample::{Sorted, Words, SPELL, STRIP};
use super::{parallel, scratch, share};
use crate::sys::bytes;
use crate::{Error, Memory};
use core::ops::Range;

#[inline(always)]
pub(crate) fn parity(s: impl Lanes, x: u64) -> u8 {
    x.count_ones() as u8 & s.one()
}
#[inline(always)]
pub(crate) fn dot(s: impl Lanes, a: &[u8], b: &[u64]) -> u8 {
    let mut t = 0;
    for (a, b) in a.as_chunks::<8>().0.iter().zip(b) {
        t ^= u64::from_le_bytes(*a) & b;
    }
    parity(s, t)
}
/// Rows of bits in an array of bytes: row i starts at byte i x `pitch`. Zeros are read past the end of the array.
#[derive(Clone, Copy)]
pub(crate) struct Rows<'a> {
    pub bytes: &'a [u8],
    pub pitch: usize,
}
impl Rows<'_> {
    fn from(self, at: usize) -> Self {
        Rows { bytes: &self.bytes[at..], ..self }
    }
    #[inline(always)]
    fn get<R: Reg>(&self, r: R, i: usize, at: usize) -> R::R {
        #[cold]
        fn end(x: &[u8]) -> [u8; 64] {
            core::array::from_fn(|i| x.get(i).map_or(0, |x| *x))
        }
        let x = &self.bytes[i * self.pitch + at..];
        if x.len() >= 64 {
            r.ld8(x, 0)
        } else {
            r.ld8(&end(x), 0)
        }
    }
}
/// Bit i < 128 belongs to word i.
pub(crate) type Cells = [u64; 2];
/// Room for sums of the products of l rows and n rows, at most 128 each. It starts with zeros.
fn dots_room([l, n]: [usize; 2]) -> usize {
    assert!(l <= 128 && n <= 128);
    (l * n).next_multiple_of(4096) + (n + 16) * STRIP / 4
}
/// Adds the products of the rows of `a` and `b` on the first `len` bytes, at most STRIP. One side has zeros from there to a multiple of 64.
fn dots_add<S: Lanes>(s: S, size: [usize; 2], len: usize, a: Rows, b: Rows, room: &mut [u32]) {
    /// Copies registers of rows from..to, in turns of I rows.
    #[inline(always)]
    fn pack<R: Reg, const I: usize>(r: R, a: Rows, [from, to, len]: [usize; 3], o: &mut [u32]) {
        for i in 0..to - from {
            let o = &mut o[i / I * I * STRIP / 4 + i % I * R::N..];
            for c in 0..len.div_ceil(4 * R::N) {
                r.st(o, c * I * R::N, a.get(r, from + i, 4 * R::N * c));
            }
        }
    }
    /// Cell j l + i gets a number with the parity of a product.
    #[inline(always)]
    fn go<R: Reg, const I: usize, const J: usize>(
        r: R,
        [l, count]: [usize; 2],
        len: usize,
        a: Rows,
        b: Rows,
        cells: &mut [u32],
        room: &mut [u32],
    ) {
        let (n, (x, y)) = (R::N, room.split_at_mut(I * STRIP / 4));
        pack::<R, J>(r, b, [0, count, len], y);
        for i in (0..l).step_by(I) {
            pack::<R, I>(r, a, [i, l.min(i + I), len], x);
            // sums with rows past the end are dropped
            for (y, cells) in y.chunks_exact(J * STRIP / 4).zip(cells[..l * count].chunks_mut(J * l)) {
                let mut sum = [[r.all(0); I]; J];
                for (x, y) in x.chunks_exact(I * n).zip(y.chunks_exact(J * n)).take(len.div_ceil(4 * n)) {
                    for i in 0..I {
                        for j in 0..J {
                            sum[j][i] = r.xor_and(sum[j][i], r.ld(x, i * n), r.ld(y, j * n));
                        }
                    }
                }
                // lane c of the first two registers gets the sum of the lanes of register c
                let (sum, mut o) = (sum.as_flattened_mut(), [0; 32]);
                macro_rules! fold { ($($h:literal)*) => {$( if $h < n { for c in 0..(I * J).div_ceil(2 * $h) {
                    let x = r.unzip(sum[2 * c], sum[(2 * c + 1).min((I * J).div_ceil($h) - 1)]);
                    sum[c] = x.0 ^ x.1;
                } } )*}; }
                fold!(1 2 4 8);
                r.st(&mut o, 0, sum[0]);
                r.st(&mut o, n, sum[1]);
                for (cells, o) in cells.chunks_exact_mut(l).zip(o.as_chunks::<I>().0) {
                    cells[i..].iter_mut().zip(o).for_each(|(c, o)| *c ^= o);
                }
            }
        }
    }
    let (sums, room) = room.split_at_mut((size[0] * size[1]).next_multiple_of(4096));
    macro_rules! go {
        ($f:expr) => {
            s.run(
                #[inline(always)]
                || $f(s.reg(), size, len, a, b, sums, room),
            )
        };
    }
    if S::Reg::N == 16 {
        go!(go::<_, 6, 4>)
    } else if S::Reg::WHOLE {
        go!(go::<_, 4, 2>)
    } else {
        go!(go::<_, 2, 2>)
    }
}
/// Adds the sums in `room` to the cells, and clears the bits from l on.
fn dots_end<S: Lanes>(s: S, l: usize, room: &mut [u32], cells: &mut [Cells]) {
    s.run(
        #[inline(always)]
        || {
            for (j, o) in cells.iter_mut().enumerate() {
                room[j * l..][..l].iter().enumerate().for_each(|(i, x)| o[i / 64] ^= ((x.count_ones() as u8 & s.one()) as u64) << (i % 64));
                (0..2).for_each(|h| o[h] &= (!0u128 >> (128 - l) >> (64 * h)) as u64);
            }
        },
    )
}
/// Adds to bit i of cells j the product of row i < l of `a` and row j of `b`, on the first `kb` bytes. One side has zeros from there to a multiple of 64.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dots<S: Lanes>(
    s: S,
    mem: Memory,
    threads: usize,
    kb: usize,
    l: usize,
    a: Rows,
    b: Rows,
    cells: &mut [Cells],
) -> Result<(), Error> {
    let size = [l, cells.len()];
    let mut room = scratch::<u32>(dots_room(size) * threads.min(kb.div_ceil(STRIP)), mem)?;
    let mut rooms: Vec<_> = room.chunks_mut(dots_room(size)).collect();
    share(&mut rooms, (0..kb).step_by(STRIP), |room, at| dots_add(s, size, STRIP.min(kb - at), a.from(at), b.from(at), room));
    rooms.into_iter().for_each(|room| dots_end(s, l, room, cells));
    Ok(())
}
/// From l bits for each of the cells, one after the other, and back.
pub(crate) fn unpack(l: usize, table: &[u8], cells: &mut [Cells]) {
    for (n, o) in cells.as_flattened_mut().iter_mut().enumerate() {
        let at = n / 2 * l + n % 2 * 64;
        *o = (table.iter().skip(at / 8).take(9).rev().fold(0, |o, x| o << 8 | *x as u128) >> (at % 8)) as u64;
    }
}
pub(crate) fn pack(l: usize, cells: &[Cells], table: &mut [u8]) {
    for (n, x) in cells.as_flattened().iter().enumerate() {
        let at = n / 2 * l + n % 2 * 64;
        table.iter_mut().skip(at / 8).zip(((*x as u128) << (at % 8)).to_le_bytes()).for_each(|(o, x)| *o |= x);
    }
}
/// The first or the second halves of l words.
pub(crate) fn half(bits: &[u64], l: usize, n: usize) -> Rows<'_> {
    Rows { bytes: bytes(&bits[n * bits.len() / l / 2..]), pitch: 8 * bits.len() / l }
}

/// y_i = u_i + A v_i for l words, at most 128. The words go in planes of 64, which share each piece of the matrix.
/// `table` gets two numbers for each row from k on, a multiple of 1024 rows: bit i is its product with v_i plus its bit k + i.
/// `sums` gets the same for the sum of the rows of each equal part of the table (again a multiple of 1024 rows), computed from that sum and not from the table.
#[allow(clippy::too_many_arguments)]
pub(crate) fn syndromes<S: Lanes>(
    s: S,
    k: usize,
    l: usize,
    mem: Memory,
    threads: usize,
    m: &Matrix,
    w: &Words,
    y: &mut [u8],
    table: &mut [u64],
    sums: &mut [u64],
) -> Result<(), Error> {
    if const { S::DRAW > 0 } {
        // Public outcome; see gather.rs.
        if let Some(pass) = grid(k, w.t, l, S::DRAW == 1).map_or(Ok(None), |grid| Pass::new(s, k, l, grid, mem, w))? {
            return pass.products(s, mem, threads, m, y, table, sums);
        }
    }
    let (kb, kw, planes) = (k / 8, k / 64, l.div_ceil(64));
    let (batch, blocks) = (1024, kw.div_ceil(2) + 1);
    // in plane q, bit i of the entry of v for column c is bit c of word 64 q + i, and likewise for the rows of A v; column k + i has bit i alone
    let mut v = scratch::<u64>(blocks * planes * 128, mem)?;
    let mut av = scratch::<u64>(k.next_multiple_of(batch) * planes, mem)?;
    let mut room = scratch::<u64>(4096 * threads, mem)?;
    for (c, i) in (0..kw + 2).flat_map(|c| (0..l).map(move |i| (c, i))) {
        v[(i / 64 * 2 * blocks + c) * 64 + i % 64] = *w.hi(i).get(c).unwrap_or(&(((c == kw + i / 64) as u64) << (i % 64)));
    }
    v.as_chunks_mut().0.iter_mut().for_each(transpose);
    // what each batch adds to `sums`; a batch of the table that is left out keeps a mark of its own
    let (tall, mut added) = (table.len() / sums.len().max(1), scratch::<u64>(2 * k.div_ceil(batch) + table.len() / batch, mem)?);
    added.iter_mut().enumerate().for_each(|(n, o)| *o = 1 << (n / 2 % 64));
    let todo =
        (0..).step_by(batch).zip(av.chunks_exact_mut(batch * planes)).chain((k..).step_by(batch).zip(table.chunks_exact_mut(batch * 2)));
    let mut todo: Vec<_> = todo.zip(added.as_chunks_mut::<2>().0).collect();
    // the table comes first, so on one thread a lasting fault in the seed reaches y too
    todo.rotate_left(k.div_ceil(batch));
    let (part, size) = (todo.len().div_ceil(threads), room.len() / threads);
    parallel(todo.chunks_mut(part).zip(room.chunks_mut(size)), |(todo, room)| {
        let (mut u, mut all, last) = (vec![0; batch], vec![[0; 8]; blocks], todo[todo.len() - 1].0 .0); // public
        for &mut ((first, ref mut av), ref mut added) in todo {
            #[cfg(test)]
            if crate::tests::gather::left_out(first) {
                continue;
            }
            let more = (first >= k) as usize;
            u.iter_mut().zip(first as u64..).for_each(|(u, i)| *u = i);
            m.columns(s, &u, (kw + 2 * more).div_ceil(2), |j, x| {
                let parts = 4 * j..(4 * j + 4).min(2 * kw + 4 * more);
                if planes == 1 {
                    by_bytes::<1>(x, &v, parts, room)
                } else {
                    by_bytes::<2>(x, &v, parts, room)
                }
                x[..more * x.len()]
                    .iter()
                    .flat_map(|x| x.0.as_flattened())
                    .for_each(|x| all[j] = core::array::from_fn(|n| all[j][n] ^ x[n]));
            });
            av.fill(0);
            let step = if more == 1 { [1, 2] } else { [batch, 1] };
            room[..planes * batch]
                .iter_mut()
                .enumerate()
                .for_each(|(n, x)| av[n % planes * step[0] + n / planes * step[1]] = core::mem::take(x));
            if more == 1 {
                **added = [0; 2];
                if (first - k + batch) % tall == 0 || first == last {
                    let row: Vec<_> =
                        all.as_flattened().as_chunks().0.iter().flat_map(|[a, b]| ((a ^ b ^ (a ^ b) >> 32) as u32).to_le_bytes()).collect();
                    for i in 0..l {
                        added[i / 64] |= ((dot(s, &row, w.hi(i)) ^ row[kb + i / 8] >> (i % 8) & 1) as u64) << (i % 64);
                    }
                    all.fill([0; 8]);
                }
            }
        }
    });
    for (n, x) in added[2 * k.div_ceil(batch)..].iter().enumerate() {
        sums[n / 2 * batch / tall * 2 + n % 2] ^= x;
    }
    let per = batch / 64;
    for c in 0..k / 64 {
        for q in 0..planes {
            let av = &mut av.as_chunks_mut::<64>().0[(c / per * planes + q) * per + c % per];
            transpose(av);
            for i in 64 * q..l.min(64 * q + 64) {
                y[i * kb + 8 * c..][..8].copy_from_slice(&(av[i % 64] ^ w.lo(i)[c]).to_le_bytes());
            }
        }
    }
    Ok(())
}
/// The slack of `send` for l words of t places. It is exceeded with chance under 1.4 / 2^bits, by Hoeffding's bound
/// (347/1000 > ln(2)/2). From t = 192 on, the rows that fill up cost a factor under (1 + exp(-t/32))^128 < 1.4.
pub(crate) fn slack(l: usize, t: usize, bits: usize) -> usize {
    if t < 192 {
        l * t
    } else {
        ((l * t) as u64 * bits as u64 * 347 / 1000).isqrt() as usize + 2
    }
}
/// The sender's products, in strips of columns: `done` gets the place and length in bytes of each strip of the x_j + A^T w_j, in rows that it may change, as many as l rounded up to eights.
/// The cells get the products of the `la` rows of `by_w` with the w_j, and of `by_z` with the A^T w_j. Gives the number of rows made, and the or of what `done` gave.
///
/// The places from k on of all words are moved together into a list, in which a word has at least as many entries as a chunk (pairs of row 0 fill up). So a chunk holds
/// the start of one word at most, or the end of the list, and the sum of all rows before that is kept. These sums move together, and neighbours are added.
/// Public outcome: if the list has over l t / 2 + `slack` entries, l t rows are made. Needs t > 8, k < 2^19 and l <= 128.
#[allow(clippy::too_many_arguments)]
pub(crate) fn send<S: Lanes>(
    s: S,
    k: usize,
    mem: Memory,
    threads: usize,
    matrix: &Matrix,
    w: &Sorted,
    slack: usize,
    la: usize,
    by_w: Rows,
    by_z: Option<Rows>,
    cells: &mut [Cells],
    done: impl Fn(usize, usize, &mut [[u64; PITCH]]) -> u8 + Sync,
) -> Result<(usize, u8), Error> {
    let ([l, t], kb) = (w.size(), k / 8);
    let (n, g) = ((l * t + 16).next_power_of_two().max(256), (3 * t / 64).max(1));
    let (mut both, mut masks) = (scratch::<u32>(2 * n + 4 * PAD, mem)?, scratch::<u16>(n / 4 * stages(n).div_ceil(4) as usize, mem)?);
    let (list, dist) = both.split_at_mut(n + 2 * PAD);
    let got = s.run(
        #[inline(always)]
        || {
            let mut got = 0u32;
            for j in 0..l {
                let count = w.places(j)[..t].iter().fold(0u32, |o, x| o.wrapping_add((k as u32 - 1).wrapping_sub(*x) >> 31));
                let short = count.wrapping_sub(8 * g as u32);
                let count = count.wrapping_add(1u32.wrapping_sub(short) & !1 & s.neg(short));
                for i in (0..t).step_by(16) {
                    let x = s.sub32(s.ld32(w.places(j), i), s.splat32(k as u32));
                    s.st32(list, PAD + j * t + i, s.xor_and(x, x, s.bit(x, 31)));
                    s.st32(
                        dist,
                        PAD + j * t + i,
                        s.splat32(((j * t) as u32).wrapping_sub(got))
                            & s.bit(s.sub32(s.iota(), s.splat32(count.wrapping_sub(i as u32))), 31),
                    );
                }
                list[PAD + j * t] |= 1 << 31;
                got = got.wrapping_add(count);
            }
            (list[PAD + l * t], dist[PAD + l * t]) = (1 << 31, ((l * t) as u32).wrapping_sub(got));
            got
        },
    );
    plan(s, dist, &mut masks, n);
    apply(s, list, &masks, n);
    let most = (l * t).min(l * t / 2 + slack);
    let list = &list[PAD..][..(if s.neg((most as u32).wrapping_sub(got)) == 0 { most } else { l * t } + 1).next_multiple_of(8)];
    let chunks = list.len().div_ceil(8 * g);
    // no sum moves further than `far`
    let far = chunks - l - 1;
    let steps = (0..).map(|b| 1 << b).take_while(|h| *h <= far);
    let mut rows = scratch::<u64>(list.len() + chunks * (g + 7 + steps.clone().count()), mem)?;
    let (rows, on) = rows.split_at_mut(list.len());
    let (on, moves) = on.split_at_mut(chunks * (g + 7));
    s.run(
        #[inline(always)]
        || {
            let (iota, mut seen) = (s.ld64(&[0, 1, 2, 3, 4, 5, 6, 7], 0) ^ s.splat32(s.neg(0)), 0u32);
            for (c, ((list, rows), on)) in list.chunks(8 * g).zip(rows.chunks_mut(8 * g)).zip(on.chunks_exact_mut(g + 7)).enumerate() {
                let (mut at, mut first, last) = (s.zero(), s.zero(), s.widen(list, list.len() - 8));
                for i in (0..list.len()).step_by(8) {
                    let live = s.sub64(iota | s.splat64((8 * g * c + i) as u64), s.splat64(got as u64 + 1));
                    at = s.xor_and(at, s.neg64(s.shl64(s.widen(list, i), 32) & live), iota | s.splat64(i as u64 | 1 << 31));
                }
                let at = s.to64(at).iter().fold(0, |o, x| o | x) as u32;
                let (start, at) = (s.neg(at), at & !0 >> 1);
                (dist[c], dist[chunks + c], seen) = ((c as u32).wrapping_sub(seen) & start, 0, seen.wrapping_sub(start));
                // the group with the start goes first, and the last group takes its place
                s.st64(on, 0, s.neg64(s.sub64(iota, s.splat64(at as u64 & 7))));
                on[8..].iter_mut().zip(0u32..).for_each(|(o, i)| *o = s.neg(i.wrapping_sub(at >> 3)) as i32 as u64);
                for i in (0..list.len()).step_by(8) {
                    let (x, here) = (s.widen(list, i), s.splat32(s.neg((i as u32 ^ at & !7 ^ s.neg(0)).wrapping_sub(1))));
                    first = s.xor_and(first, x, here);
                    let (x, to) = if i + 8 < list.len() { (s.sel(here, x, last), i + 8) } else { (first, 0) };
                    rows[to..].iter_mut().zip(s.to64(x & s.splat64(!0 >> 33))).for_each(|(o, x)| *o = x);
                }
            }
            // as in route.rs
            for (h, moves) in steps.clone().zip(moves.chunks_exact_mut(chunks)) {
                for (i, come) in moves.iter_mut().enumerate() {
                    let [go, now] = [dist[i], dist[i + h]].map(|x| s.neg((x & h as u32).wrapping_neg()));
                    (*come, dist[i]) = (now as i32 as u64, dist[i + h] & now | dist[i] & !(go | now));
                }
            }
        },
    );
    drop((both, masks));
    let made = matrix.pool(s, mem, rows, on, g)?;
    let (wide, tall, size) =
        (STRIP >> (0..2).filter(|b| threads > 1 && kb << b < 4 * threads * STRIP).count(), chunks.max(2 * l + 8), [la, l]);
    let (rooms, small) = (threads.min(kb.div_ceil(wide)), SPELL + dots_room(size));
    let (mut a, mut b, mut gave) = (scratch::<u64>(tall * PITCH * rooms, mem)?, scratch::<u32>(small * rooms, mem)?, [1; 256]);
    let mut rooms: Vec<_> = a.as_chunks_mut::<PITCH>().0.chunks_mut(tall).zip(b.chunks_mut(small)).collect();
    // a strip that is left out counts as 1
    let (moves, gave) = (&*moves, &mut gave[..kb.div_ceil(wide)]);
    share(&mut rooms, (0..).step_by(wide).zip(&mut *gave), |(z, b), (at, gave)| {
        let (to, (room, sums)) = (kb.min(at + wide), b.split_at_mut(SPELL));
        let mut dots = |a: Rows, b: &[[u64; PITCH]]| {
            dots_add(s, size, to - at, a.from(at), Rows { bytes: bytes(b.as_flattened()), pitch: 8 * PITCH }, sums)
        };
        matrix.sums(s, &made, [at, to], z);
        s.run(
            #[inline(always)]
            || {
                for c in (0..(to - at) / 8).step_by(16) {
                    macro_rules! chain {
                        ($from:expr, $to:expr, $h:expr, $i:ident, $x:ident, $y:ident => $e:expr) => {
                            let mut x = [s.ld64(&z[$from], c), s.ld64(&z[$from], c + 8)];
                            for $i in ($from..$to).step_by($h) {
                                for q in 0..2 {
                                    let ($x, $y) = (x[q], s.ld64(&z[$i + $h], c + 8 * q));
                                    s.st64(&mut z[$i], c + 8 * q, $e);
                                    x[q] = $y;
                                }
                            }
                        };
                    }
                    for (h, moves) in steps.clone().zip(moves.chunks_exact(chunks)) {
                        for from in 0..h {
                            chain!(from, (chunks - h).min(l + 1 + far / (2 * h) * 2 * h), h, i, x, y => s.sel(s.splat64(moves[i]), x, y));
                        }
                    }
                    chain!(0, l, 1, i, x, y => x ^ y);
                }
            },
        );
        by_z.into_iter().for_each(|v| dots(v, z));
        w.spell::<S, false>(s, 0, [1, at, to], room, z[l..2 * l].as_flattened_mut(), PITCH);
        dots(by_w, &z[l..]);
        w.spell::<S, true>(s, 0, [0, at, to], room, z[..l].as_flattened_mut(), PITCH);
        *gave = done(at, to - at, &mut z[..l.next_multiple_of(8)]);
    });
    rooms.into_iter().for_each(|(_, b)| dots_end(s, la, &mut b[SPELL..], cells));
    Ok((rows.len(), gave.iter().fold(s.neg(0) as u8, |o, x| o | x)))
}
/// Of a 64 x 64 bit matrix.
#[inline(always)]
pub(crate) fn transpose(x: &mut [u64; 64]) {
    let (mut h, mut m) = (32, !0u64 >> 32);
    while h > 0 {
        for i in (0..64).filter(|i| i & h == 0) {
            let t = (x[i] >> h ^ x[i + h]) & m;
            (x[i], x[i + h]) = (x[i] ^ t << h, x[i + h] ^ t);
        }
        h /= 2;
        m ^= m << h;
    }
}
/// The method of four Russians: all sums of eight entries of v are made, and bytes of the matrix, which are public, choose among them.
/// An entry holds all P planes, and a part has 32 columns. `room` starts with the sums for the rows.
#[inline(always)]
fn by_bytes<const P: usize>(a: &[Tile], v: &[u64], parts: Range<usize>, room: &mut [u64]) {
    let (sums, t) = room.as_chunks_mut::<P>().0.split_at_mut(128 * a.len());
    let t: &mut [[[u64; P]; 256]; 4] = t.as_chunks_mut().0.first_chunk_mut().unwrap();
    let add = |x: [u64; P], y: [u64; P]| core::array::from_fn(|p| x[p] ^ y[p]);
    for n in parts {
        for (i, t) in t.iter_mut().enumerate() {
            for b in 0..8 {
                let (v, (old, new)) = (core::array::from_fn(|p| v[p * v.len() / P + 32 * n + 8 * i + b]), t.split_at_mut(1 << b));
                new.iter_mut().zip(old).for_each(|(new, old)| *new = add(*old, v));
            }
        }
        for (a, sums) in a.iter().zip(sums.as_chunks_mut::<4>().0.as_chunks_mut::<32>().0) {
            for (a, sums) in a.0.as_flattened().iter().zip(sums) {
                let [x, y] = a.as_chunks().0[n % 4];
                for (o, x) in sums.iter_mut().zip([x, x >> 32, y, y >> 32]) {
                    *o = t.iter().zip(x.to_le_bytes()).fold(*o, |o, (t, x)| add(o, t[x as usize]));
                }
            }
        }
    }
}
