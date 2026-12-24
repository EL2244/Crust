//! The coin streams and the exact samplers of section 2 of the SPEC.md of eKEX.
use super::field::Field;
use crate::{sys, Error};

const GROUP: usize = 8 * 136;
pub(crate) struct Stream {
    /// The input up to its first padding byte; word 9 takes the number of the block.
    start: [u64; 11],
    next: u64,
    bytes: [u8; 128 + GROUP],
    at: usize,
}
impl Drop for Stream {
    fn drop(&mut self) {
        sys::wipe(&mut self.start);
        sys::wipe(&mut self.bytes);
    }
}
impl Stream {
    /// The seed has 64 bytes.
    pub(crate) fn new(seed: &[u8], usage: u8, round: usize, run: u32) -> Stream {
        let mut start = [0; 11];
        (start[0], start[10]) = (4 | (usage as u64) << 8 | (round as u64) << 16 | (run as u64) << 32, 0x1f);
        start[1..9].iter_mut().zip(seed.as_chunks().0).for_each(|(w, x)| *w = u64::from_le_bytes(*x));
        Stream { start, next: 0, bytes: [0; 128 + GROUP], at: 128 + GROUP }
    }
    /// Keeps the unread bytes, at most 128, and appends eight blocks.
    #[inline(never)]
    fn refill(&mut self) {
        self.bytes.copy_within(GROUP.., 0);
        self.at -= GROUP;
        let mut a = [[0; 8]; 25];
        (0..11).for_each(|j| a[j] = [self.start[j]; 8]);
        (a[9], a[16]) = (core::array::from_fn(|l| self.next + l as u64), [1 << 63; 8]);
        self.next += 8;
        sys::keccak8(&mut a);
        for (o, x) in self.bytes[128..].as_chunks_mut::<8>().0.iter_mut().zip(a.as_flattened()) {
            *o = x.to_le_bytes();
        }
        sys::wipe(&mut a);
    }
    /// The next n <= 128 bytes.
    #[inline(always)]
    pub(crate) fn take(&mut self, n: usize) -> &[u8] {
        if self.at + n > self.bytes.len() {
            self.refill();
        }
        self.at += n;
        &self.bytes[self.at - n..self.at]
    }
    pub(crate) fn word(&mut self) -> u16 {
        u16::from_le_bytes(self.take(2).try_into().unwrap())
    }
    /// Uniform symbols. The time depends on the rejected bytes only.
    pub(crate) fn symbols(&mut self, f: Field, out: &mut [u8]) -> Result<(), Error> {
        let (limit, mut done, mut misses, mut worst) = ((256 / f.p as u32 * f.p as u32) as u8, 0, 0u32, 0);
        while done < out.len() {
            for x in self.take((out.len() - done).min(128)) {
                out[done] = *x;
                done += (*x < limit) as usize;
                misses = if *x < limit { 0 } else { misses + 1 };
                worst |= misses;
            }
            if worst >= 64 {
                return Err(Error::Sampler);
            }
        }
        f.scale(out, 1);
        Ok(())
    }
    /// n signs: 255 for -1 and 0 for +1.
    pub(crate) fn signs(&mut self, n: usize) -> Vec<u8> {
        let mut s = Vec::with_capacity(n + 7);
        for _ in 0..n.div_ceil(8) {
            let x = self.take(1)[0];
            s.extend((0..8).map(|i| (x >> i & 1).wrapping_neg()));
        }
        s.truncate(n);
        s
    }
    /// The new position and the sign of each of n coordinates.
    pub(crate) fn mask(&mut self, n: usize) -> Result<(Vec<u32>, Vec<u8>), Error> {
        let mut keys = vec![u64::MAX; n.next_power_of_two()];
        for _ in 0..8 {
            for (j, k) in keys[..n].iter_mut().enumerate() {
                *k = u64::from_le_bytes(self.take(8).try_into().unwrap()) & !0xffff | j as u64;
            }
            sort(&mut keys);
            if keys[..n].windows(2).fold(0, |tie, k| tie | ((k[0] ^ k[1]) >> 16 == 0) as u8) == 0 {
                let to = keys[..n].iter().map(|k| *k as u32 & 0xffff).collect();
                sys::wipe(&mut keys);
                return Ok((to, self.signs(n)));
            }
        }
        Err(Error::Sampler)
    }
}
/// A bitonic sorting network; the length is a power of two.
fn sort(x: &mut [u64]) {
    let order = |(a, b): (&mut u64, &mut u64)| (*a, *b) = ((*a).min(*b), (*a).max(*b));
    let mut size = 2;
    while size <= x.len() {
        for c in x.chunks_exact_mut(size) {
            let (a, b) = c.split_at_mut(size / 2);
            a.iter_mut().zip(b.iter_mut().rev()).for_each(order);
        }
        let mut part = size / 2;
        while part > 1 {
            for c in x.chunks_exact_mut(part) {
                let (a, b) = c.split_at_mut(part / 2);
                a.iter_mut().zip(b).for_each(order);
            }
            part /= 2;
        }
        size *= 2;
    }
}
