//! Tests. The toy sets exist only here.
use crate::scheme::sample::{free_places, Sorted, Words};
use crate::scheme::{keccak::xof, lanes::Lanes, matrix::Matrix};
use crate::*;
use std::collections::BTreeSet;
pub(crate) mod gather;
pub(crate) mod kem;
mod system;

/// The back ends that this processor has.
pub(crate) fn here() -> impl Iterator<Item = Backend> {
    [Backend::Avx512, Backend::Avx2, Backend::Portable].into_iter().filter(|&b| b.resolve() == b)
}
pub(crate) fn options(backend: Backend) -> Options {
    Options { memory: Memory::BestEffort, backend, threads: 1 }
}
pub(crate) fn hex(x: &[u8]) -> String {
    x.iter().map(|b| format!("{b:02x}")).collect()
}

/// Words from 8 bytes a place, which are reduced to ranks: the places in the order drawn (by plain code), sorted, and as bits.
pub(crate) struct Drawn(Vec<u32>, pub Sorted, Words);
impl Drawn {
    pub fn new(s: impl Lanes, k: usize, t: usize, raw: &[u8]) -> Drawn {
        let ranks: Vec<_> = raw.as_chunks().0.iter().enumerate().map(|(n, x)| u64::from_le_bytes(*x) % (2 * k - n % t) as u64).collect();
        let order: Vec<_> =
            ranks.chunks(t).flat_map(|r| (0..t).map(|j| r[..j].iter().rev().fold(r[j], |x, y| x + (x >= *y) as u64) as u32)).collect();
        let x = free_places(s, k, t, Memory::BestEffort, sys::bytes(&ranks)).unwrap();
        assert!(order.chunks(t).enumerate().all(|(i, o)| x.places(i)[..t].iter().rev().eq(&BTreeSet::from_iter(o.to_vec()))));
        let bits = x.bits(s, Memory::BestEffort, sys::Keep::ZeroInChild).unwrap();
        Drawn(order, x, bits)
    }
    pub fn places(&self, i: usize) -> &[u32] {
        &self.0[i * self.t..][..self.t]
    }
    pub fn has(&self, i: usize, p: u32) -> bool {
        self.lo(i).iter().chain(self.hi(i)).nth(p as usize / 64).unwrap() >> (p % 64) & 1 == 1
    }
}
impl core::ops::Deref for Drawn {
    type Target = Words;
    fn deref(&self) -> &Words {
        &self.2
    }
}

/// Entropy that is the same in every run.
pub(crate) struct Draws {
    pub i: u32,
    pub n: u32,
}
impl Entropy for Draws {
    fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
        xof(out, 0, &[&self.i.to_le_bytes(), &self.n.to_le_bytes(), &[0; 4]]);
        self.n = self.n.wrapping_add(1);
        Ok(())
    }
}
