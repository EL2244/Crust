//! Encryption from LWE, modulo 8191.
use super::keccak::{States, RATE};
use super::{How, Plan, LB, SEED};
use crate::sys::{narrow, narrow_mut, opaque_zero, Buf, Cpu};
use crate::Error;
use core::array::from_fn;

const Q: i16 = 8191;
/// Fills its argument with the next bytes of the coins.
pub(crate) type Coins<'a> = &'a mut dyn FnMut(&mut [u8]);

/// The residue in 0..=8190 of a number under 2^27 in size. By `Plan::checked` every sum here is under 2^26.
#[inline(always)]
pub(crate) fn reduce(x: i32) -> i16 {
    let fold = |x: i32| (x & 8191) + (x >> 13);
    let x = fold(fold(x + (8191 << 15)));
    (x + ((x + 1) >> 13)) as i16 & Q
}
/// Its lowest bit is 1 if x, a number of 13 bits, lies in 2048..=6143.
#[inline(always)]
fn middle(x: i16) -> u8 {
    ((x + 2048) >> 12) as u8
}
#[inline(always)]
pub(crate) fn dot(a: &[i16], b: &[i16]) -> i32 {
    a.iter().zip(b).map(|(&a, &b)| a as i32 * b as i32).sum()
}
/// Eight numbers of 13 bits fill 13 bytes.
pub(crate) fn pack(numbers: &[i16], out: &mut [u8]) {
    assert!(13 * numbers.len() == 8 * out.len());
    for (x, out) in numbers.as_chunks::<8>().0.iter().zip(out.as_chunks_mut::<13>().0) {
        out.copy_from_slice(&x.iter().rfold(0, |all, &x| (all << 13) | x as u16 as u128).to_le_bytes()[..13]);
    }
}
/// For public bytes only.
pub(crate) fn unpack(bytes: &[u8]) -> Vec<i16> {
    let eight = |b: &[u8; 13]| -> [i16; 8] {
        let all = u128::from_le_bytes(from_fn(|i| if i < 13 { b[i] } else { 0 }));
        from_fn(|i| (all >> (13 * i)) as i16 & Q)
    };
    bytes.as_chunks().0.iter().map(eight).collect::<Vec<_>>().into_flattened()
}

/// Replaces each 8191 in a column, which is public.
#[inline(always)]
pub(crate) fn replace(column: &mut [i16], spares: &[i16]) {
    let mut spares = spares.iter().copied().filter(|&a| a != Q);
    for part in column.chunks_mut(256) {
        if part.iter().fold(0, |any, a| any | (a + 1)) > Q {
            part.iter_mut().filter(|a| **a == Q).for_each(|a| *a = spares.next().unwrap_or(0));
        }
    }
}
/// Calls `f` with k and the columns k to k + 7 of the matrix, for every eighth k.
fn columns(h: How, seed: &[u8], f: &mut dyn FnMut(usize, [&[i16]; 8])) -> Result<(), Error> {
    const WORDS: usize = RATE / 8;
    let (n, len) = (h.p.n, WORDS * h.p.blocks);
    let pitch = len.next_multiple_of(8);
    let mut room = h.scratch::<u64>(8 * pitch)?;
    // The input for k = 0, with the byte that ends it. k goes into bytes 2 to 5 of the last word.
    let input = [&[58, h.p.pid], seed, &[0, 0, 0, 0, 0x1f, 0]].concat();
    let input: [u64; 6] = from_fn(|i| u64::from_le_bytes(input.as_chunks().0[i]));
    for k in (0..n).step_by(8) {
        let last = from_fn(|l| input[5] | (((k + l) as u64) << 16));
        let mut states = States::absorb(h.cpu, input[..5].iter().map(|&word| [word; 8]).chain([last]));
        for at in (0..len).step_by(WORDS) {
            h.cpu.keccak8(&mut states);
            for l in 0..8 {
                room[l * pitch + at..][..WORDS].iter_mut().zip(&states.0).for_each(|(o, word)| *o = word[l] & 0x1fff_1fff_1fff_1fff);
            }
        }
        for numbers in room.chunks_mut(pitch) {
            let (column, spares) = narrow_mut(&mut numbers[..len]).split_at_mut(n);
            h.cpu.run(
                #[inline(always)]
                || replace(column, spares),
            );
        }
        f(k, from_fn(|l| &narrow(&room[l * pitch..])[..n]));
    }
    Ok(())
}

/// Sorts sixteen lists side by side by Batcher's merge exchange, a fixed network.
pub(crate) fn sort(cpu: Cpu, x: &mut [[u32; 16]]) {
    let top = x.len().next_power_of_two() / 2;
    let halves = || core::iter::successors(Some(top), |q| Some(q / 2));
    for p in halves().take_while(|&p| p > 0) {
        for (r, d) in [(0, p)].into_iter().chain(halves().take_while(|&q| q > p).map(|q| (p, q - p))) {
            cpu.run(
                #[inline(always)]
                || exchange(x, p, r, d),
            )
        }
    }
}
/// Its top bit is 1 if a > b.
#[inline(always)]
fn borrow(a: u32, b: u32) -> u32 {
    (a & !b) | (!(a ^ b) & b.wrapping_sub(a))
}
/// Puts places i and i + d in order for every i with i & p = r.
#[inline(always)]
fn exchange(x: &mut [[u32; 16]], p: usize, r: usize, d: usize) {
    let (nil, mut i) = (opaque_zero(), r);
    while i + d < x.len() {
        let (mut low, mut high) = (x[i], x[i + d]);
        for l in 0..16 {
            let (a, b) = (low[l], high[l]);
            let change = ((borrow(a, b) as i32 >> 31) as u32 ^ nil) & (a ^ b);
            (low[l], high[l]) = (a ^ change, b ^ change);
        }
        (x[i], x[i + d]) = (low, high);
        i = (((i | p) + 1) & !p) | r;
    }
}
/// The next `count` secret vectors of the coins, 2n entries each.
pub(crate) fn sample(h: How, count: usize, coins: Coins) -> Result<Buf<i16>, Error> {
    let len = 2 * h.p.n;
    let list: Vec<u32> = (0..4).flat_map(|size| core::iter::repeat_n(size as u32, h.p.counts[size])).collect();
    let (mut out, mut copies, mut r) = (h.scratch::<i16>(count * len)?, h.scratch::<u32>(16 * len)?, h.scratch::<u32>(len)?);
    let copies = copies.as_chunks_mut::<16>().0;
    for group in out.chunks_mut(16 * len) {
        // Until the copies are sorted, an entry is 1 or -1.
        for (vector, l) in group.chunks_mut(len).zip(0..16) {
            coins(narrow_mut(&mut r));
            copies.iter_mut().zip(&*r).zip(&list).for_each(|((copy, r), size)| copy[l] = (r & !3) | size);
            let one = 1 ^ opaque_zero();
            vector.iter_mut().zip(&*r).for_each(|(x, r)| *x = 1 - 2 * (r & one) as i16);
        }
        sort(h.cpu, copies);
        // A wrong sort would give weak vectors that still decrypt. Only a fault can fail this test, so its outcome is public.
        let all = copies.as_flattened();
        if (all.iter().zip(&all[16..]).fold(0, |any, (&a, &b)| any | borrow(a, b)) ^ opaque_zero()) >> 31 != 0 {
            return Err(Error::SelfTest);
        }
        for (vector, l) in group.chunks_mut(len).zip(0..16) {
            vector.iter_mut().zip(&*copies).for_each(|(x, copy)| *x *= (copy[l] & 3) as i16);
        }
    }
    Ok(out)
}

/// Writes the y_i after the seed in `pk`, and gives the secret vectors (u_i, v_i).
pub(crate) fn key(h: How, coins: Coins, pk: &mut [u8]) -> Result<Buf<i16>, Error> {
    let (n, (seed, y)) = (h.p.n, pk.split_at_mut(SEED));
    let (mut kept, mut sums, mut row) = (h.kept(h.p.la * 2 * n)?, h.scratch::<i32>(h.p.la * n)?, h.scratch::<i16>(n)?);
    // y is made from the copy that is kept, so that the check value of a stored key covers that copy.
    kept.copy_from_slice(&sample(h, h.p.la, coins)?);
    columns(h, seed, &mut |k, a| {
        for (sums, vector) in sums.chunks_mut(n).zip(kept.chunks(2 * n)) {
            h.cpu.run(
                #[inline(always)]
                || {
                    for (a, &v) in a.iter().zip(&vector[n + k..]) {
                        // 3 x 8190 fits in 16 bits.
                        sums.iter_mut().zip(*a).for_each(|(sum, a)| *sum += (a * v) as i32);
                    }
                },
            )
        }
    })?;
    for ((vector, sums), y) in kept.chunks(2 * n).zip(sums.chunks(n)).zip(y.chunks_mut(h.p.syndrome())) {
        row.iter_mut().zip(vector).zip(sums).for_each(|((y, u), sum)| *y = reduce(*u as i32 + sum));
        pack(&row, y);
    }
    Ok(kept)
}
/// The check of the public key: whether the y_i are well formed and look uniform. The outcome is public.
pub(crate) fn check(p: &Plan, y: &[u8]) -> bool {
    y.chunks(p.syndrome()).map(unpack).all(|y| {
        let count: usize = y.iter().map(|&x| middle(x) as usize & 1).sum();
        y.iter().fold(0, |any, x| any | (x + 1)) <= Q && p.n / 4 <= count && count <= 3 * p.n / 4
    })
}
/// Where y_i . w_j comes from. The recipient stores no y_i, and computes u_i . w_j + v_i . (A^T w_j) from the secret vectors.
#[derive(Clone, Copy)]
pub(crate) enum Recipient<'a> {
    Public(&'a [i16]),
    Own(&'a [i16]),
}
/// Writes the body of a ciphertext: the z_j, and then the numbers b that carry the message.
pub(crate) fn body(h: How, seed: &[u8], to: Recipient, message: &[u8], coins: Coins, out: &mut [u8]) -> Result<(), Error> {
    let (n, la, vectors) = (h.p.n, h.p.la, sample(h, LB, coins)?);
    let (mut numbers, w) = (h.scratch::<i16>(LB * (n + la))?, |j: usize| &vectors[(2 * j + 1) * n..][..n]);
    // z_j is A^T w_j at first.
    let (z, b) = numbers.split_at_mut(LB * n);
    columns(h, seed, &mut |k, a| {
        for (k, a) in [k, k + 4].into_iter().zip(a.as_chunks::<4>().0) {
            for j in (0..LB).step_by(2) {
                for (j, sums) in [j, j + 1].into_iter().zip(h.cpu.dots(*a, [w(j), w(j + 1)])) {
                    z[j * n + k..][..4].copy_from_slice(&sums.map(reduce));
                }
            }
        }
    })?;
    let one = 1 ^ opaque_zero() as u8;
    for (j, z) in z.chunks_mut(n).enumerate() {
        for (i, c) in (0..la).zip(j * la..) {
            let product = match to {
                Recipient::Public(y) => dot(&y[i * n..][..n], w(j)),
                Recipient::Own(key) => dot(&key[2 * i * n..][..n], w(j)) + dot(&key[(2 * i + 1) * n..][..n], z),
            };
            b[c] = reduce(product + 4096 * ((message[c / 8] >> (c % 8)) & one) as i32);
        }
        z.iter_mut().zip(&vectors[2 * j * n..]).for_each(|(z, x)| *z = reduce((*z + x) as i32));
    }
    pack(&numbers, out);
    Ok(())
}
/// Decodes a body with the secret vectors in `key`. The message must be zero beforehand.
pub(crate) fn decode(p: &Plan, key: &[i16], body: &[u8], message: &mut [u8]) {
    let (z, b) = body.split_at(LB * p.syndrome());
    let (b, one) = (unpack(b), 1 ^ opaque_zero() as u8);
    for (j, z) in z.chunks(p.syndrome()).map(unpack).enumerate() {
        for (c, v) in (j * p.la..).zip(key.chunks(2 * p.n).map(|vector| &vector[p.n..])) {
            message[c / 8] |= (middle(reduce(b[c] as i32 - dot(&z, v))) & one) << (c % 8);
        }
    }
}
