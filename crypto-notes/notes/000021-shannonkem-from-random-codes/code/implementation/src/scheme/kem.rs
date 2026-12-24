//! Key generation, encapsulation and decapsulation.
use super::code::{self, slot, Level, MessageCode, Mix, SLOT};
use super::keccak::{more, start, xof, xof_by, RATE};
use super::lanes::{Job, Lanes};
use super::matrix::Matrix;
use super::products::{dots, half, pack, send, slack, syndromes, unpack, Cells, Rows};
use super::reg::Reg;
use super::sample::{free_places, ranks, Words};
use super::tree::Tree;
use super::{both, parallel, scratch};
use crate::sys::{bytes, Buf, Keep};
use crate::{Error, Memory};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

/// Bytes of the seed of the matrix, a multiple of 8, and of the salt.
pub(crate) const SEED: usize = 40;
pub(crate) const SALT: usize = 32;
/// Bytes of the pre-key, of the tag, of the part of the tag that determines the masks, and of the hash of a public key.
pub(crate) const PRE_KEY: usize = 40;
pub(crate) const TAG: usize = 232;
const MASK_SEED: usize = 80;
pub(crate) const PKH: usize = 64;
/// A secret is ROOT bytes for the secret vectors and PRE_KEY bytes for implicit rejection.
pub(crate) const ROOT: usize = 80;
pub(crate) const KEPT: usize = ROOT + PRE_KEY;
/// Only SHORT bytes are stored, from which the secret is derived.
pub(crate) const SHORT: usize = 48;
/// Bytes of a link and of a share of the chain.
pub(crate) const LINK: usize = 26;
const TRIES: u64 = 100;

/// l words (secret vectors) of 2k bits with t ones.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Side {
    pub(crate) k: usize,
    pub(crate) t: usize,
    pub(crate) l: usize,
}
#[derive(Clone, Copy, Debug)]
pub struct Plan {
    pub(crate) id: u8,
    /// The words of the key and of the sender.
    pub(crate) a: Side,
    pub(crate) b: Side,
    /// Message bytes, and the bits in use of the last one.
    pub(crate) mb: usize,
    pub(crate) last: u8,
    /// Calls in the chain before the coins, and the bound 2^-rare on the chance of a public outcome.
    pub(crate) links: u32,
    pub(crate) rare: usize,
    pub(crate) code: MessageCode,
    /// The bounds of the overlap test; see `overlap` and `crowded`.
    pub(crate) top: u32,
    pub(crate) caps: [u32; 2],
    pub(crate) cells: usize,
    pub(crate) pk: usize,
    pub(crate) ct: usize,
    /// The mask of the fill bits in the last byte of a ciphertext, and the length of the shared key.
    pub(crate) fill: u8,
    pub(crate) key: usize,
}
impl Plan {
    #[allow(clippy::too_many_arguments)]
    pub(crate) const fn new(
        id: u8,
        k: usize,
        [ta, tb]: [usize; 2],
        [la, lb]: [usize; 2],
        [m, links, rare]: [usize; 3],
        rows: usize,
        [top, o, c]: [u32; 3],
        key: usize,
        clip: u32,
        upper: Level,
        lower: Level,
    ) -> Plan {
        let (mb, cells, code) = (m.div_ceil(8), la * lb, MessageCode::new(rows, [lb / rows, la], clip, upper, lower));
        assert!(
            k % 64 == 0 && k < 1 << 19 && la <= 128 && ta < k && tb < k && lb <= 128 && lb % rows == 0 && cells < 1 << 14 && top < 1 << 30
        );
        assert!(4 + SEED + SALT + mb + LINK < RATE && 1 <= links && links <= 1 << 16);
        assert!(
            upper.k * upper.h < m
                && m <= code.bits()
                && ta >= 8
                && tb > 8
                && k + (lb + 3 << SLOT) <= 1 << 20
                && (k + la).div_ceil(128) <= 1 << 16
        ); // last: the ranges of the counters
        let (pk, ct) = (SEED + la * k / 8, SALT + TAG + lb * k / 8 + cells.div_ceil(8));
        Plan {
            id,
            a: Side { k, t: ta, l: la },
            b: Side { k, t: tb, l: lb },
            mb,
            last: 255 >> (8 * mb - m),
            links: links as u32,
            rare,
            code,
            top,
            caps: [o, c],
            cells,
            pk,
            ct,
            fill: !(255 >> (cells.next_multiple_of(8) - cells)),
            key,
        }
    }
    pub(crate) fn slack(&self) -> usize {
        slack(self.b.l, self.b.t, self.rare + 2)
    }
    /// The id, which enters every hash.
    pub(crate) fn id(&self) -> &[u8] {
        core::slice::from_ref(&self.id)
    }
}
#[derive(Clone, Copy)]
pub(crate) struct How<'a> {
    pub p: &'a Plan,
    pub mem: Memory,
    pub threads: usize,
}

const DEPTH: usize = 6;
/// The sum over the places of 2^(words that hold the place), or at least 2^30 if a place is held by DEPTH words.
pub(crate) fn overlap<S: Lanes>(s: S, p: &Side, w: &Words) -> u64 {
    s.run(
        #[inline(always)]
        || {
            let mut sum = 2 * p.k as u64;
            for at in (0..w.all(0).len()).step_by(8) {
                // over[j] marks the places held by more than j words
                let mut over = [s.zero(); DEPTH];
                for i in 0..p.l {
                    let x = s.ld64(w.all(i), at);
                    for j in (1..DEPTH).rev() {
                        over[j] = over[j] | over[j - 1] & x;
                    }
                    over[0] = over[0] | x;
                }
                for j in 0..DEPTH {
                    sum += (s.to32(s.sum8(s.ones8(over[j]))).iter().sum::<u32>() as u64) << if j + 1 < DEPTH { j } else { 30 };
                }
            }
            sum
        },
    )
}
/// Zero if no word has over `o` places that another word holds too, and no two words share over `c` places.
/// `shared` is room for 16 numbers a word.
pub(crate) fn crowded<S: Lanes>(s: S, p: &Side, w: &Words, [o, c]: [u32; 2], shared: &mut [u32]) -> u32 {
    // a part that is left out fails
    let (n, pairs) = (w.all(0).len(), &mut [!0; 32][..p.l.div_ceil(4)]);
    let alone = || {
        s.run(
            #[inline(always)]
            || {
                let mut bad = 0;
                shared.fill(0);
                for at in (0..n).step_by(8) {
                    let mut over = [s.zero(); 2];
                    for i in 0..p.l {
                        let x = s.ld64(w.all(i), at);
                        over = [over[0] | x, over[1] | over[0] & x];
                    }
                    for i in 0..p.l {
                        let x = s.add32(s.ld32(shared, 16 * i), s.sum8(s.ones8(over[1] & s.ld64(w.all(i), at))));
                        s.st32(shared, 16 * i, x);
                    }
                }
                for i in 0..p.l {
                    bad |= o.wrapping_sub(shared[16 * i..][..16].iter().sum());
                }
                bad
            },
        )
    };
    let four = |(i, out): (usize, &mut u32)| {
        s.run(
            #[inline(always)]
            || {
                let mut bad = 0;
                // squares of g x g words; words past the end are read as the last
                macro_rules! squares {
                    ($g:literal) => {
                        for (i, j) in (i..p.l.min(i + 4)).step_by($g).flat_map(|i| (i..p.l).step_by($g).map(move |j| (i, j))) {
                            let [x, y]: [[_; $g]; 2] = [i, j].map(|i| core::array::from_fn(|c| &w.all((i + c).min(p.l - 1))[..n]));
                            let mut all = [[[0; 16]; $g]; $g];
                            for from in (0..n).step_by(224) {
                                let mut sum = [[s.zero(); $g]; $g];
                                for at in (from..n.min(from + 224)).step_by(8) {
                                    for a in 0..$g {
                                        for b in 0..$g {
                                            sum[a][b] = s.add32(sum[a][b], s.ones8(s.ld64(x[a], at) & s.ld64(y[b], at)))
                                        }
                                    }
                                }
                                for a in 0..$g {
                                    for b in 0..$g {
                                        all[a][b] = s.to32(s.add32(s.ld32(&all[a][b], 0), s.sum8(sum[a][b])))
                                    }
                                }
                            }
                            for (_, both) in
                                all.as_flattened().iter().enumerate().filter(|(c, _)| i + c / $g < j + c % $g && j + c % $g < p.l)
                            {
                                bad |= c.wrapping_sub(both.iter().sum());
                            }
                        }
                    };
                }
                if S::Reg::N == 16 {
                    squares!(4)
                } else {
                    squares!(2)
                }
                *out = bad
            },
        )
    };
    let bad = both(|| parallel((0..p.l).step_by(4).zip(&mut *pairs), four), alone).1;
    s.neg(pairs.iter().fold(bad, |o, x| o | x))
}

pub(crate) const ODD: u64 = 0x9e37_79b9_7f4a_7c15;
/// What the short strings of a loaded key add to the checksum of its words.
pub(crate) fn mark(kept: &[u8], seed: &[u8]) -> u64 {
    kept.as_chunks()
        .0
        .iter()
        .chain(seed.as_chunks().0)
        .map(|x| u64::from_le_bytes(*x))
        .fold(ODD, |o, x| (o ^ x ^ (o ^ x) >> 32).wrapping_mul(ODD).rotate_left(29))
}
#[inline(always)]
pub(crate) fn checksum<S: Lanes>(s: S, words: &[u64]) -> u64 {
    // each step is one to one and carries, so that a pattern written over zeros does not cancel
    let mut o = s.splat64(ODD) ^ s.iota();
    for x in words.as_chunks::<8>().0 {
        o = o ^ s.ld64(x, 0);
        o = o ^ s.shr64(o, 32);
        o = s.rol64::<29>(s.sub64(o, s.shl64(o, 21)));
    }
    s.to64(o).iter().fold(0, |o, x| (o ^ x).wrapping_mul(ODD).rotate_left(29))
}
/// Compares the sum of each part of the table, and the checksum of the words, with those kept. Public outcome: only damage makes them differ.
pub(crate) fn sound<S: Lanes>(s: S, mark: u64, words: &[u64], table: &[u64], sums: &[u64]) -> Result<(), Error> {
    let (check, sums) = sums.split_first().unwrap();
    let differ = s.run(
        #[inline(always)]
        || {
            let mut differ = checksum(s, words) ^ mark ^ check;
            for (t, sum) in table.chunks_exact(2 * table.len() / sums.len()).zip(sums.as_chunks::<2>().0) {
                let mut x = s.zero();
                for t in t.as_chunks::<8>().0 {
                    x = x ^ s.ld64(t, 0);
                }
                let x = s.to64(x);
                differ |= x[0] ^ x[2] ^ x[4] ^ x[6] ^ sum[0] | x[1] ^ x[3] ^ x[5] ^ x[7] ^ sum[1];
            }
            s.neg(((differ | differ.wrapping_neg()) >> 32) as u32)
        },
    );
    if differ == 0 {
        Ok(())
    } else {
        Err(Error::Malformed)
    }
}

/// Finds the first try that passes the overlap test, and gives its number and its words as bits. `pk` gets the seed.
/// If it has room for the rest, that is computed, with `table` and the `sums` that `sound` checks.
pub(crate) struct Gen<'a> {
    pub h: How<'a>,
    pub kept: &'a [u8],
    pub table: &'a mut [u64],
    pub sums: &'a mut [u64],
    pub pk: &'a mut [u8],
}
impl Job for Gen<'_> {
    type Out = Result<(u64, Buf<u64>), Error>;
    fn run<S: Lanes>(self, s: S) -> Self::Out {
        let Gen { h, kept, table, sums, pk } = self;
        let (seed, y) = pk.split_at_mut(SEED);
        let (mut stream, mut room) = (scratch::<u64>(50, h.mem)?, scratch::<u32>(16 * h.p.a.l, h.mem)?);
        let [stream, before] = stream.as_chunks_mut().0 else { unreachable!() };
        start(s, stream, 16, &[&[h.p.id], &kept[..ROOT]]);
        more(s, stream, seed);
        let draw = |stream: &mut [u64; 25], keep| {
            let mut numbers = scratch::<u8>(8 * h.p.a.l * h.p.a.t, h.mem)?;
            more(s, stream, &mut numbers);
            ranks(h.p.a.k, h.p.a.t, &mut numbers);
            #[cfg(test)]
            crate::tests::kem::FAULT.take().map(|f| f(&mut numbers, stream));
            free_places(s, h.p.a.k, h.p.a.t, h.mem, &numbers)?.bits(s, h.mem, keep)
        };
        let mut find = || {
            for n in 0..TRIES {
                *before = *stream;
                let w = draw(stream, Keep::AcrossFork)?;
                // Public outcome: a try that fails is thrown away, and tries are independent.
                let mut passes = |w: &Words| {
                    let (more, sum) = both(|| crowded(s, &h.p.a, w, h.p.caps, &mut room), || overlap(s, &h.p.a, w));
                    s.neg(((h.p.top as u64).wrapping_sub(sum) >> 32) as u32 | more) == 0
                };
                if passes(&w) {
                    return Ok((n, w));
                }
                // Public outcome: only a fault makes a second run of the try differ.
                drop(w);
                let again = passes(&draw(before, Keep::ZeroInChild)?);
                let differ = before.iter().zip(&*stream).fold(s.neg(0) as u64, |o, (a, b)| o | a ^ b);
                if again || s.neg(((differ | differ.wrapping_neg()) >> 32) as u32) != 0 {
                    return Err(Error::Malformed);
                }
            }
            Err(Error::Sampler)
        };
        let (n, w) = find()?;
        if !y.is_empty() {
            syndromes(s, h.p.a.k, h.p.a.l, h.mem, h.threads, &Matrix::new(h.p.a.k, seed, h.p.id()), &w, y, table, &mut sums[1..])?;
            // the checksum comes from a second copy of the words, so that a fault in drawing them is seen
            let again = draw(before, Keep::ZeroInChild)?;
            sums[0] = s.run(
                #[inline(always)]
                || checksum(s, again.bits()),
            );
            sound(s, 0, w.bits(), table, sums)?;
        }
        Ok((n, w.into_bits()))
    }
}

/// The sum of the shares, from byte LINK % 8 on. Each call takes one block, in which only the number and the link change.
pub(crate) fn chain<S: Lanes>(s: S, h: How, x: [&[u8]; 3]) -> Result<Buf<u64>, Error> {
    let (mut b, mut room) = (scratch::<u8>(RATE, h.mem)?, scratch::<u64>(4 + 25, h.mem)?);
    let (at, (sum, a)) = (
        [&[30], h.p.id()].iter().chain(&x).fold(0, |at, x| (b[at..][..x.len()].copy_from_slice(x), at + x.len()).1),
        room.split_last_chunk_mut().unwrap(),
    );
    b[RATE - 1] = 0x80;
    b[at + 2 + LINK] |= 0x1f;
    for j in 0..h.p.links {
        b[at..at + 2].copy_from_slice(&(j as u16).to_le_bytes());
        a.fill(0);
        s.sponge(a, b.as_chunks().0, &mut []);
        b[at + 2..][..LINK].copy_from_slice(&bytes(a)[..LINK]);
        sum.iter_mut().zip(&a[LINK / 8..]).for_each(|(o, x)| *o ^= x);
    }
    Ok(room)
}
/// Pre-key, tag, the ranks for the sender's words, and the fill byte.
pub(crate) fn coins<S: Lanes>(s: S, h: How, seed: &[u8], salt: &[u8], msg: &[u8]) -> Result<Buf<u8>, Error> {
    let mut raw = scratch::<u8>(PRE_KEY + TAG + 8 * h.p.b.l * h.p.b.t + 1, h.mem)?;
    xof_by(s, &mut raw, 17, &[h.p.id(), seed, salt, msg, &bytes(&chain(s, h, [seed, salt, msg])?)[LINK % 8..][..LINK]]);
    parallel(raw[PRE_KEY + TAG..].chunks_mut(64 * h.p.b.t), |x| ranks(h.p.b.k, h.p.b.t, x));
    Ok(raw)
}

/// The pads and multipliers under a tag, which may be secret.
pub(crate) fn mixes(p: &Plan, tag: &[u8], mix: &mut [Mix]) {
    let mut raw = [[0; 4]; 3];
    for (o, n) in mix.iter_mut().zip((p.b.l << SLOT) as u32..) {
        xof(raw.as_flattened_mut(), 18, &[p.id(), &tag[..MASK_SEED], &n.to_le_bytes()]);
        let [pad, a, b] = raw.map(u32::from_le_bytes);
        *o = [pad, p.code.upper.multiplier(a), p.code.lower.multiplier(b)];
    }
}
/// The padded input of the hash that gives the mask of slot 0.
#[inline(always)]
fn front<S: Lanes>(s: S, p: &Plan, tag: &[u8]) -> [S::V; 25] {
    let (mut b, mut a) = ([0; 136], [s.zero(); 25]);
    (b[0], b[1], b[MASK_SEED + 6], b[135]) = (18, p.id, 0x1f, 0x80);
    b[2..MASK_SEED + 2].copy_from_slice(&tag[..MASK_SEED]);
    for (a, b) in a.iter_mut().zip(b.as_chunks().0) {
        *a = s.splat64(u64::from_le_bytes(*b));
    }
    a
}
/// The blocks that hold the masks of eight slots. The mask of slot n, with more bits up to 128, is pair of words number n / 8 mod 8.
#[inline(always)]
fn mask_blocks<S: Lanes>(s: S, front: &[S::V; 25], n: S::V) -> [S::V; 25] {
    let mut a = *front;
    a[MASK_SEED / 8] = a[MASK_SEED / 8] | s.shl64(s.sel(s.splat64(7), s.shr64(n, 3), n), 16);
    s.keccak8(&mut a);
    a
}
/// The masks of eight slots, whose numbers may be secret.
#[inline(always)]
fn masks<S: Lanes>(s: S, front: &[S::V; 25], n: S::V) -> [S::V; 2] {
    let mut a = mask_blocks(s, front, n);
    for b in [3, 2, 1] {
        let m = s.neg64(s.shl64(n, 61 - b));
        for i in 0..1 << b {
            a[i] = s.sel(m, a[i], a[i + (1 << b)]);
        }
    }
    [a[0], a[1]]
}

/// Where y . w comes from: the rows of the public key, or the owner's words, since y . w = u . w + v . z before x and the slot row are added to z.
#[derive(Clone, Copy)]
enum Key<'a> {
    Public(&'a [u8]),
    Own(&'a [u64]),
}

/// The core ciphertext and the pre-key. `out` gets each piece of the ciphertext with its offset; the result is the or of what it gives.
#[allow(clippy::too_many_arguments)]
fn encrypt<S: Lanes>(
    s: S,
    h: How,
    seed: &[u8],
    key: Key,
    salt: &[u8],
    msg: &[u8],
    pre_key: &mut [u8],
    out: impl Fn(usize, &[u8]) -> u8 + Sync,
) -> Result<u8, Error> {
    let How { p, mem, threads } = h;
    let (l, kb, seen) = (p.a.l, p.a.k / 8, AtomicUsize::new(0));
    let out = |at, x: &[u8]| (seen.fetch_add(x.len(), Relaxed), out(at, x)).1;
    let mut small = scratch::<u32>(4 * p.code.rows + p.b.l + 8, mem)?;
    let (mix, x) = small.split_at_mut(3 * p.code.rows);
    let (mix, (x, slots)) = (mix.as_chunks_mut().0, x.split_at_mut(p.code.rows));
    let raw = coins(s, h, seed, salt, msg)?;
    let (fill, raw) = raw.split_last().unwrap();
    let (head, raw) = raw.split_at(PRE_KEY + TAG);
    let (w, tag) = (free_places(s, p.b.k, p.b.t, mem, raw)?, &head[PRE_KEY..]);
    pre_key.copy_from_slice(&head[..PRE_KEY]);
    mixes(p, tag, mix);
    code::encode(s, &p.code, msg, mix, x);
    for j in 0..p.b.l {
        slots[j] = (j << SLOT) as u32 | slot(s, x[j / p.code.cols], j % p.code.cols);
    }
    let (matrix, cells, slots) = (&Matrix::new(p.a.k, seed, p.id()), &mut [[0; 2]; 128][..p.b.l], &*slots);
    let mut rows = scratch::<u64>(p.b.l.next_multiple_of(8) * matrix.kept(), mem)?;
    parallel(cells.chunks_mut(8).zip(rows.as_chunks_mut().0.chunks_mut(matrix.kept())).enumerate(), |(n, (cells, rows))| {
        s.run(
            #[inline(always)]
            || {
                // slot numbers enter as inputs of the hash only
                let n = s.widen(slots, 8 * n);
                let (d, mask) = (matrix.strings(s, kb / 8, s.add32(n, s.splat64(p.b.k as u64)), rows), masks(s, &front(s, p, tag), n));
                let more = [s.to64(d[0] ^ mask[0]), s.to64(d[1] ^ mask[1])];
                cells.iter_mut().enumerate().for_each(|(j, o)| *o = [more[0][j], more[1][j]]);
            },
        )
    });
    let (by_w, by_z) = match key {
        Key::Public(bytes) => (Rows { bytes, pitch: kb }, None),
        Key::Own(a) => (half(a, l, 0), Some(half(a, l, 1))),
    };
    let (_, gave) = send(s, p.b.k, mem, threads, matrix, &w, p.slack(), l, by_w, by_z, cells, |at, len, z| {
        z.as_chunks_mut().0.iter_mut().zip(rows.as_chunks().0.chunks(matrix.kept())).for_each(|(z, u)| matrix.add(u, [at, at + len], z));
        z[..p.b.l].iter().zip((SALT + TAG + at..).step_by(kb)).fold(0, |o, (z, at)| o | out(at, &bytes(z)[..len]))
    })?;
    let table = &mut [0; 2048][..p.cells.div_ceil(8)];
    pack(l, cells, table);
    table[(p.cells - 1) / 8] |= fill & p.fill;
    let gave = gave | out(0, salt) | out(SALT, tag) | out(p.ct - table.len(), table);
    assert!(seen.into_inner() == p.ct);
    Ok(gave)
}

/// Turns a core ciphertext into the one that is sent, and back.
pub(crate) fn relabel(ct: &mut [u8], pkh: &[u8]) {
    ct[SALT + TAG - PKH..SALT + TAG].iter_mut().zip(pkh).for_each(|(c, x)| *c ^= x);
}
fn digest<S: Lanes>(s: S, p: &Plan, pkh: &[u8], ct: &[u8]) -> [u8; 56] {
    let mut o = [0; 56];
    Tree(&mut o, 24, p.id, pkh, ct).run(s);
    o
}
/// The key that is handed out. The secret enters a hash of one block.
fn shared_key(id: &[u8], key: &mut [u8], pre_key: &[u8], ct: &[u8], digest: [u8; 56]) {
    xof(key, 20, &[id, pre_key, &ct[..SALT], &digest]);
}

/// Ciphertext and key from `fresh` = salt | message.
pub(crate) struct Enc<'a> {
    pub h: How<'a>,
    pub pk: &'a [u8],
    pub pkh: &'a [u8],
    pub fresh: &'a [u8],
    pub ct: &'a mut [u8],
    pub key: &'a mut [u8],
}
impl Job for Enc<'_> {
    type Out = Result<(), Error>;
    fn run<S: Lanes>(self, s: S) -> Self::Out {
        let Enc { h, pk, pkh, fresh, ct, key } = self;
        let mut small = scratch::<u8>(PRE_KEY + h.p.mb, h.mem)?;
        let ((pre_key, msg), ct) = (small.split_at_mut(PRE_KEY), Mutex::new(ct));
        msg.copy_from_slice(&fresh[SALT..]);
        msg[h.p.mb - 1] &= h.p.last;
        encrypt(s, h, &pk[..SEED], Key::Public(&pk[SEED..]), &fresh[..SALT], msg, pre_key, |at, x| {
            (ct.lock().unwrap()[at..][..x.len()].copy_from_slice(x), 0).1
        })?;
        let ct = ct.into_inner().unwrap();
        shared_key(h.p.id(), key, pre_key, ct, digest(s, h.p, pkh, ct));
        relabel(ct, pkh);
        Ok(())
    }
}

/// The cells of `ct` with z_j . v_i added: in each column the table entry and mask of its slot, and noise.
pub(crate) fn strip<S: Lanes>(s: S, h: How, w: &[u64], ct: &[u8], y: &mut [Cells]) -> Result<(), Error> {
    let (l, kb, z) = (h.p.a.l, h.p.a.k / 8, &ct[SALT + TAG..]);
    unpack(l, &z[h.p.b.l * kb..], y);
    dots(s, h.mem, h.threads, kb, l, half(w, l, 1), Rows { bytes: z, pitch: kb }, y)
}
/// The distance of each slot from the cells `y` of its column. The table is read in order.
pub(crate) fn distances<S: Lanes>(s: S, h: How, table: &[u64], tag: &[u8], y: &[Cells]) -> Result<Buf<u8>, Error> {
    let (p, b) = (h.p, SLOT);
    let mut d = scratch::<u8>(p.b.l << b, h.mem)?;
    parallel(d.chunks_mut(1 << b).enumerate(), |(j, d)| {
        s.run(
            #[inline(always)]
            || {
                let (front, all, mut a) = (front(s, p, tag), !0u128 >> (128 - p.a.l), [s.zero(); 25]);
                for ((d, t), n) in
                    d.as_chunks_mut::<8>().0.iter_mut().zip(table[j * 2 << b..].as_chunks::<16>().0).zip((j << b..).step_by(8))
                {
                    if n % 64 == 0 {
                        a = mask_blocks(s, &front, s.ld64(&[0, 1, 2, 3, 4, 5, 6, 7], 0) | s.splat64(n as u64));
                    }
                    let (low, high) = (a[n / 4 % 16], a[n / 4 % 16 + 1]);
                    let low = s.to64(s.xor_and(s.splat64(y[j][0]), low, s.splat64(all as u64)));
                    let high = s.to64(s.xor_and(s.splat64(y[j][1]), high, s.splat64((all >> 64) as u64)));
                    for i in 0..8 {
                        d[i] = ((low[i] ^ t[2 * i]).count_ones() + (high[i] ^ t[2 * i + 1]).count_ones()) as u8;
                    }
                }
            },
        )
    });
    Ok(d)
}

/// Needs no public key. Decodes, encrypts again, compares every byte, and takes the pre-key or the rejection string under a mask.
pub(crate) struct Dec<'a> {
    pub h: How<'a>,
    pub seed: &'a [u8],
    /// The secret and the hash of the public key.
    pub kept: &'a [u8],
    pub words: &'a [u64],
    pub table: &'a [u64],
    pub sums: &'a [u64],
    /// A private copy, which becomes the core ciphertext.
    pub ct: &'a mut [u8],
    pub key: &'a mut [u8],
    /// Gets the mask, all ones for a refusal, if refusals are shown.
    pub shown: Option<&'a mut u8>,
}
impl Job for Dec<'_> {
    type Out = Result<(), Error>;
    fn run<S: Lanes>(self, s: S) -> Self::Out {
        let Dec { h, seed, kept, words, table, sums, ct, key, shown } = self;
        let (pkh, mut small) = (&kept[KEPT..], scratch::<u8>(PRE_KEY + h.p.mb, h.mem)?);
        let (pre_key, msg) = small.split_at_mut(PRE_KEY);
        relabel(ct, pkh);
        let ct = &*ct;
        let check = || {
            let (mut mix, y) = (vec![[0; 3]; h.p.code.rows], &mut [[0; 2]; 128][..h.p.b.l]);
            let (done, whole) = both(|| strip(s, h, words, ct, y), || sound(s, mark(kept, seed), words, table, sums));
            whole.and(done)?;
            mixes(h.p, &ct[SALT..], &mut mix);
            code::decode(s, &h.p.code, h.mem, h.threads, &mix, &mut distances(s, h, table, &ct[SALT..], y)?, msg)?;
            msg[h.p.mb - 1] &= h.p.last;
            let differ = encrypt(s, h, seed, Key::Own(words), &ct[..SALT], msg, pre_key, |at, x| {
                s.run(|| x.iter().zip(&ct[at..][..x.len()]).fold(s.neg(0) as u8, |d, (a, b)| d | a ^ b))
            })?;
            let refuse = s.neg((differ as u32).wrapping_neg()) as u8;
            for (a, z) in pre_key.iter_mut().zip(&kept[ROOT..KEPT]) {
                *a ^= (*a ^ z) & refuse;
            }
            Ok::<_, Error>(refuse)
        };
        let (refuse, digest) = both(check, || digest(s, h.p, pkh, ct));
        let refuse = refuse?;
        shared_key(h.p.id(), key, pre_key, ct, digest);
        if let Some(o) = shown {
            *o = refuse
        }
        Ok(())
    }
}
