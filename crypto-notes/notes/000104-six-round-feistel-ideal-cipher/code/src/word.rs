//! Words of n bits, a random generator, and small hashing helpers.
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::BitXor;
use std::sync::atomic::{AtomicU64, Ordering};

// L: number of 64-bit limbs of a word.  VL: limbs of the bit-vector of formal variables.
#[cfg(size = "short")]
pub const L: usize = 1;
#[cfg(size = "short")]
pub const VL: usize = 8;
#[cfg(size = "long")]
pub const L: usize = 8;
#[cfg(size = "long")]
pub const VL: usize = 6;

static MASK: AtomicU64 = AtomicU64::new(!0);
/// Sets the word length for the one-limb build (n <= 64).
pub fn set_bits(n: u32) {
    MASK.store(if n >= 64 { !0 } else { (1u64 << n) - 1 }, Ordering::Relaxed)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct W(pub [u64; L]);
impl W {
    pub const ZERO: W = W([0; L]);
    /// A linear 64-bit fingerprint (the word itself in the one-limb build).
    #[inline]
    pub fn fp(&self) -> u64 {
        self.0[0]
    }
    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&x| x == 0)
    }
}
impl BitXor for W {
    type Output = W;
    #[inline]
    fn bitxor(mut self, o: W) -> W {
        for i in 0..L {
            self.0[i] ^= o.0[i]
        }
        self
    }
}

/// The mixing function of SplitMix64.
#[inline]
pub fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

#[derive(Clone)]
pub struct Rng(u64, u64);
impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(mix(seed ^ 0x9e3779b97f4a7c15), mix(seed.wrapping_mul(3) ^ 0x5851f42d4c957f2d))
    }
    /// A generator whose output is a fixed function of (seed, tag, words): lazy sampling
    /// in which the value drawn at a point does not depend on the order of the queries.
    pub fn at(seed: u64, tag: u64, ws: &[&W]) -> Rng {
        let mut r = Rng::new(seed ^ mix(tag));
        for w in ws {
            for &x in &w.0 {
                r.0 = mix(r.0 ^ x).wrapping_add(r.1);
                r.1 = mix(r.1.rotate_left(17) ^ x.wrapping_mul(0xd6e8feb86659fd93)) ^ r.0;
            }
        }
        r
    }
    #[inline]
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        mix(mix(self.0) ^ self.1)
    }
    pub fn below(&mut self, n: usize) -> usize {
        ((self.next() as u128 * n as u128) >> 64) as usize
    }
    pub fn chance(&mut self, num: usize, den: usize) -> bool {
        self.below(den) < num
    }
    pub fn word(&mut self) -> W {
        let mut w = W::ZERO;
        for i in 0..L {
            w.0[i] = self.next()
        }
        w.0[L - 1] &= MASK.load(Ordering::Relaxed);
        w
    }
    pub fn shuffle<T>(&mut self, v: &mut [T]) {
        for i in (1..v.len()).rev() {
            let j = self.below(i + 1);
            v.swap(i, j)
        }
    }
}

#[derive(Default)]
pub struct H64(u64);
impl Hasher for H64 {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, b: &[u8]) {
        for c in b.chunks(8) {
            let mut a = [0u8; 8];
            a[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(a))
        }
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        self.0 = mix(self.0.rotate_left(5) ^ x)
    }
}
pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<H64>>;

/// Fingerprint of the round point (round, key, x) from the fingerprint of x.
#[inline]
pub fn round_key(round: usize, key: u8, f: u64) -> u64 {
    f ^ mix(0x1000 + round as u64 * 256 + key as u64)
}
/// Fingerprint of a cipher point.
#[inline]
pub fn cipher_key(fwd: bool, key: u8, f0: u64, f1: u64) -> u64 {
    mix(mix(f0 ^ mix(0x9000 + fwd as u64 * 256 + key as u64)).wrapping_add(f1.rotate_left(32)) ^ f1)
}
