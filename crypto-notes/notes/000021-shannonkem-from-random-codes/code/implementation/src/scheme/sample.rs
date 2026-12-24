//! Secret vectors ("words") of fixed weight.
use super::lanes::Lanes;
use super::reg::Reg;
use super::{scratch, share};
use crate::sys::{bytes, hands, wipe, Buf, Keep};
use crate::{Error, Memory};

/// Words as lists of places, ready to be written out as bits.
pub(crate) struct Sorted {
    places: Buf<u32>,
    pieces: Buf<u32>,
    k: usize,
    t: usize,
    l: usize,
}
/// Words as bits. Each half has zeros after it up to a multiple of 2048 bits.
pub(crate) struct Words {
    dense: Buf<u64>,
    pub(crate) t: usize,
    half: usize,
}
impl Words {
    pub(crate) fn all(&self, i: usize) -> &[u64] {
        let n = 2 * self.half.next_multiple_of(32);
        &self.dense[i * n..][..n]
    }
    /// The first half of word i.
    pub(crate) fn lo(&self, i: usize) -> &[u64] {
        &self.all(i)[..self.half]
    }
    pub(crate) fn hi(&self, i: usize) -> &[u64] {
        &self.all(i)[self.half.next_multiple_of(32)..][..self.half]
    }
    /// All words, in rows of one length.
    pub(crate) fn bits(&self) -> &[u64] {
        &self.dense
    }
    pub(crate) fn into_bits(self) -> Buf<u64> {
        self.dense
    }
}

/// Writes the ranks over their bytes, 8 for each. A group of 8 to 15 places is one number, and each rank is what a product carries out of it.
/// Three factors are taken at once. The top 8 bytes, plus what the rest carries into the ranks, give the same three ranks, as their product is under 2^60.
/// Needs t >= 8 and k <= 2^19. Bytes after the last whole word stay. Not inlined, so that every build has the code that tools/trace.py runs alone.
#[inline(never)]
pub(crate) fn ranks(k: usize, t: usize, raw: &mut [u8]) {
    let mut x = [0u64; 15];
    for word in raw.as_chunks_mut::<8>().0.chunks_exact_mut(t) {
        let ((head, last), mut by) = (word.split_at_mut(t / 8 * 8 - 8), 2 * k as u64);
        macro_rules! read {
            ($group:ident) => {
                let x = &mut x[..$group.len()];
                x.iter_mut().zip(&*$group).for_each(|(x, b)| *x = u64::from_le_bytes(*b));
                for o in $group.chunks_mut(3) {
                    let (all, (top, x), mut carry) =
                        ((0..o.len() as u64).map(|i| by - i).product::<u64>(), x.split_last_mut().unwrap(), 0u64);
                    for x in x {
                        let y = *x as u128 * all as u128 + carry as u128;
                        (*x, carry) = (y as u64, (y >> 64) as u64);
                    }
                    let y = ((*top as u128) << 64 | top.wrapping_mul(all) as u128).wrapping_add(carry as u128);
                    let mut left = (y >> 64) as u64;
                    *top = y as u64;
                    for o in o {
                        let y = left as u128 * by as u128;
                        (*o, left, by) = (((y >> 64) as u64).to_le_bytes(), y as u64, by - 1);
                    }
                }
            };
        }
        for group in head.as_chunks_mut::<8>().0 {
            read!(group);
        }
        read!(last);
    }
    wipe(&mut x);
}

/// Words from their ranks, 8 bytes each: place j of a word is the free place with that number.
pub(crate) fn free_places<S: Lanes>(s: S, k: usize, t: usize, mem: Memory, raw: &[u8]) -> Result<Sorted, Error> {
    let raw = raw.as_chunks::<8>().0;
    sort(s, k, t, raw.len() / t, mem, |i| u64::from_le_bytes(raw[i]) as u32)
}

/// Pairs of registers, of a name and a load, trade places with those 2^b further on if bit `bit` + b of either name is set, for b from C - 1 down to 0.
#[inline(always)]
fn trade<R: Reg, const C: usize>(r: R, x: &mut [[R::R; 2]; 8], bit: usize) {
    macro_rules! stage { ($($b:literal: $($i:literal)*;)*) => {$($( if $b < C && $i >> C == 0 {
        (x[$i], x[$i + (1 << $b)]) = r.trade(x[$i], x[$i + (1 << $b)], bit + $b);
    } )*)*}; }
    stage!(2: 0 1 2 3; 1: 0 1 4 5; 0: 0 2 4 6;);
}
#[inline(always)]
fn pair<R: Reg>(r: R, a: &[u32], at: usize) -> [R::R; 2] {
    [r.ld(a, at), r.ld(a, at + R::N)]
}
/// `trade` on all pairs of `a`, at distances from 2^low on. A pair is read by `get`.
#[inline(always)]
fn trade_all<R: Reg, const C: usize>(r: R, a: &mut [u32], low: usize, bit: usize, get: impl Fn(R, &[u32], usize) -> [R::R; 2]) {
    let step = 2 * R::N << low;
    for a in a.chunks_exact_mut(step << C) {
        for at in (0..step).step_by(2 * R::N) {
            let mut x = [[r.all(0); 2]; 8];
            for i in 0..1 << C {
                x[i] = get(r, a, at + i * step);
            }
            trade::<R, C>(r, &mut x, bit + low);
            for i in 0..1 << C {
                r.st(a, at + i * step, x[i][0]);
                r.st(a, at + i * step + R::N, x[i][1]);
            }
        }
    }
}
/// Bits of the number of a place in its word, and of a piece in its range.
const RANK: usize = 10;
const RANGE: usize = 8;
/// Bytes of a range, and the room that `spell` needs.
pub(crate) const STRIP: usize = 4 << RANGE;
pub(crate) const SPELL: usize = 32 << RANGE;
/// Sorts the places, one word in each lane. Those in one piece of 32 bits are joined, and the pieces in use move together.
/// Ranks become places on the way. Take two neighbouring runs, each sorted, in which numbers count the places that all earlier runs leave free.
/// If a_i - i for the numbers of the first run are merged with the second run, first among equals, each number lacks the count of the a_i before it.
fn sort<S: Lanes>(s: S, k: usize, t: usize, l: usize, mem: Memory, get: impl Fn(usize) -> u32 + Sync) -> Result<Sorted, Error> {
    let (n, long) = (S::Reg::N, t.max(1 << RANGE));
    assert!(t >> RANK == 0 && k >> (34 - RANK) == 0);
    let size = n * (t + 1 + 2 * long.next_power_of_two());
    let (mut pieces, mut room) =
        (scratch::<u32>(l.next_multiple_of(n) * 2 * long, mem)?, scratch::<u32>(size * l.div_ceil(16).min(hands()), mem)?);
    let mut places = scratch::<u32>(l * t + 16, mem)?;
    share(
        &mut room.chunks_mut(size).collect::<Vec<_>>(),
        pieces.chunks_mut(n * 2 * long).zip(places[..l * t].chunks_mut(n * t)).enumerate(),
        |room, (at, (pieces, words))| {
            s.run(
                #[inline(always)]
                || {
                    let (r, n, (q, used)) = (s.reg(), S::Reg::N, room.split_at_mut(n * (t + 1)));
                    for w in 0..words.len() / t {
                        q[w..].iter_mut().step_by(n).take(t).zip((at * n + w) * t..).for_each(|(o, i)| *o = get(i) << 1);
                    }
                    // Batcher's merges of runs of p; bit 0 of a rank marks the second run
                    for p in (0..).map(|b| 1 << b) {
                        for run in q[..t * n].chunks_mut(p * n).zip([p >= t, true].iter().cycle()) {
                            let (mut off, step) = (r.all(*run.1 as u32), r.all(2 * *run.1 as u32));
                            for o in run.0.chunks_exact_mut(n) {
                                let (x, second) = (r.ld(o, 0), r.ld(o, 0) & r.all(1));
                                off = r.sub(off, second);
                                r.st(o, 0, r.shr(r.add(x, off), (p >= t) as usize));
                                off = r.add(off, r.sub(step, second));
                            }
                        }
                        if p >= t {
                            break;
                        }
                        for d in (0..=p.ilog2()).rev().map(|b| 1 << b) {
                            for j in (d % p..t - d).step_by(2 * d).filter(|j| (j ^ (j + d)) < 2 * p) {
                                let (low, high) = q[j * n..t * n].split_at_mut(d * n);
                                for (a, b) in low.chunks_exact_mut(n).zip(high.chunks_exact_mut(n)) {
                                    let x = r.order(r.ld(a, 0), r.ld(b, 0));
                                    r.st(a, 0, x.0);
                                    r.st(b, 0, x.1);
                                }
                            }
                        }
                    }
                    for (w, word) in words.chunks_exact_mut(t).enumerate() {
                        word.iter_mut().rev().zip(q[w..].iter().step_by(n)).for_each(|(o, x)| *o = *x);
                    }
                    // the second half starts a range
                    for i in 0..t {
                        let x = r.ld(q, i * n);
                        r.st(q, i * n, r.add(x, r.neg(r.sub(r.all(k as u32 - 1), x)) & r.all((k.next_multiple_of(8 * STRIP) - k) as u32)));
                    }
                    r.st(q, t * n, r.all(!0));
                    let (mut bits, mut count) = (r.all(0), r.all(0));
                    for i in 0..t {
                        let x = r.ld(q, i * n);
                        let (piece, mut bit) = (r.shr(x, 5), r.all(1));
                        for b in 0..5 {
                            bit = r.sel(r.bit(x, b), bit, r.shl(bit, 1 << b));
                        }
                        let last = r.same(piece, r.shr(r.ld(q, (i + 1) * n), 5)) ^ r.all(!0);
                        let name = r.shl(r.xor_and(piece, count, r.all((1 << RANGE) - 1)), RANK) | count ^ r.all(i as u32);
                        bits = bits | bit;
                        r.st(used, 2 * i * n, name & last);
                        r.st(used, (2 * i + 1) * n, bits & last);
                        (bits, count) = (r.xor_and(bits, bits, last), r.sub(count, last));
                    }
                    // from t on there are zeros, before and after
                    for b in 0..t.next_power_of_two().ilog2() as usize {
                        trade_all::<_, 1>(
                            r,
                            &mut used[..2 * n * t.next_multiple_of(2 << b)],
                            b,
                            0,
                            #[inline(always)]
                            |r, a, at| pair(r, a, at),
                        );
                    }
                    pieces.copy_from_slice(&used[..pieces.len()]);
                },
            )
        },
    );
    Ok(Sorted { places, pieces, k, t, l })
}
impl Sorted {
    /// The number of words and of places in each.
    pub(crate) fn size(&self) -> [usize; 2] {
        [self.l, self.t]
    }
    /// The places of word i, the greatest first, and at least 16 numbers more.
    pub(crate) fn places(&self, i: usize) -> &[u32] {
        &self.places[i * self.t..]
    }
    /// Adds bytes `from..to` of half h of the words, which lie in one range, to `rows`, from word `first` on; or puts them there, if not ADD. Both ends are rounded up to multiples of 256.
    /// The pieces of a range of 2^b differ in their numbers modulo 2^b, for every b, so a butterfly network takes them to their places.
    pub(crate) fn spell<S: Lanes, const ADD: bool>(
        &self,
        s: S,
        first: usize,
        [h, from, to]: [usize; 3],
        room: &mut [u32],
        rows: &mut [u64],
        pitch: usize,
    ) {
        s.run(
            #[inline(always)]
            || {
                let (r, n, t, g) = (s.reg(), S::Reg::N, self.t, h * self.k.div_ceil(8 * STRIP) + from / STRIP);
                let range = &mut room[..n * (2 << RANGE)];
                for (used, rows) in self.pieces.chunks_exact(2 * n * t.max(1 << RANGE)).skip(first / n).zip(rows.chunks_mut(n * pitch)) {
                    trade_all::<_, 2>(
                        r,
                        range,
                        6,
                        RANK,
                        #[inline(always)]
                        |r, _, mut at| {
                            let mut x = [r.all(0); 2];
                            loop {
                                let y = pair(r, used, at);
                                let m = r.same(r.shr(y[0], RANK + RANGE), r.all(g as u32));
                                x = [r.xor_and(x[0], y[0], m), r.xor_and(x[1], y[1], m)];
                                at += n * (2 << RANGE);
                                if at >= 2 * n * t {
                                    return x;
                                }
                            }
                        },
                    );
                    for (a, at) in range.chunks_exact_mut(128 * n).skip(from % STRIP / 256).zip((0..(to - from) / 8).step_by(32)) {
                        trade_all::<_, 3>(
                            r,
                            a,
                            3,
                            RANK,
                            #[inline(always)]
                            |r, a, at| pair(r, a, at),
                        );
                        for (a, at) in a.chunks_exact(2 * n * n).zip((at..).step_by(n / 2)) {
                            let mut y = [r.all(0); 16];
                            macro_rules! eight { ($($h:literal)*) => {$( if $h < n {
                                let mut x = [[r.all(0); 2]; 8];
                                for i in 0..8 { x[i] = pair(r, a, 2 * n * ($h + i)) }
                                trade::<_, 3>(r, &mut x, RANK);
                                for i in 0..8 { y[$h + i] = x[i][1] }
                            } )*}; }
                            eight!(0 8);
                            for (row, y) in rows.chunks_mut(pitch).zip(r.flip(y)) {
                                let y = if ADD { y ^ r.ld8(bytes(row), 8 * at) } else { y };
                                r.st64(row, at, y);
                            }
                        }
                    }
                }
            },
        )
    }
    /// All bits.
    pub(crate) fn bits<S: Lanes>(&self, s: S, mem: Memory, keep: Keep) -> Result<Words, Error> {
        let (kb, wide) = (self.k / 8, (self.k / 64).next_multiple_of(32));
        let mut room = scratch::<u32>(SPELL * self.l.div_ceil(16).min(hands()), mem)?;
        let mut dense = Buf::new(self.l * 2 * wide, mem, keep)?;
        share(&mut room.chunks_mut(SPELL).collect::<Vec<_>>(), dense.chunks_mut(32 * wide).enumerate(), |room, (i, rows)| {
            for (h, at) in (0..2).flat_map(|h| (0..kb).step_by(STRIP).map(move |at| (h, at))) {
                self.spell::<S, false>(s, 16 * i, [h, at, kb.min(at + STRIP)], room, &mut rows[h * wide + at / 8..], 2 * wide);
            }
        });
        Ok(Words { dense, t: self.t, half: self.k / 64 })
    }
}
