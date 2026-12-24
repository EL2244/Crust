//! The LWE component and the hashes that combine it with ShannonKEM. No branch, loop bound or address here depends on a secret,
//! except for outcomes marked public. Long secrets lie in a `Buf`; short ones lie on the stack, which the callers scrub.
//! Functions that the generic interface calls on secrets are never inlined, so they are compiled with the settings of this crate.
#![forbid(unsafe_code)]
pub(crate) mod combination;
pub(crate) mod encryption;
pub(crate) mod keccak;
pub(crate) mod lwe;
pub(crate) mod selftest;

use crate::sys::{opaque_zero, Buf, Cpu, Keep, Pod};
use crate::{Error, Memory};

/// The number of secret vectors of the sender.
pub(crate) const LB: usize = 16;
/// Bytes of the matrix seed, of the salt, and of salt and tag together.
pub(crate) const SEED: usize = 40;
pub(crate) const SALT: usize = 40;
pub(crate) const HEAD: usize = SALT + 232;
/// Bytes of the longest message and the longest key.
pub(crate) const MESSAGE: usize = 50;
pub(crate) const KEY: usize = 48;

/// The parameters of the LWE component, and the identifiers of both components.
pub struct Plan {
    pub(crate) id: u8,
    pub(crate) pid: u8,
    /// Bytes of the shared key and of the key of each component.
    pub(crate) kb: usize,
    pub(crate) n: usize,
    /// The number of secret vectors of the recipient.
    pub(crate) la: usize,
    /// Hash blocks for one column of the matrix.
    pub(crate) blocks: usize,
    /// How many entries of a secret vector have the absolute values 0, 1, 2 and 3.
    pub(crate) counts: [usize; 4],
}
impl Plan {
    /// What the code relies on.
    pub(crate) const fn checked(self) -> Plan {
        let [t0, t1, t2, t3] = self.counts;
        assert!(self.n & 31 == 0 && self.n <= 68 * self.blocks && self.message() <= MESSAGE && 32 <= self.kb && self.kb <= KEY);
        assert!(t0 + t1 + t2 + t3 == 2 * self.n && t1 + 2 * t2 + 3 * t3 < 8190);
        self
    }
    /// Bytes of a message, of n residues, of pk2 and of ct2.
    pub(crate) const fn message(&self) -> usize {
        LB * self.la / 8
    }
    pub(crate) const fn syndrome(&self) -> usize {
        self.n / 8 * 13
    }
    pub(crate) const fn pk(&self) -> usize {
        SEED + self.la * self.syndrome()
    }
    pub(crate) const fn ct(&self) -> usize {
        HEAD + LB * self.syndrome() + 13 * self.message()
    }
}

/// The set and the local choices of one call.
#[derive(Clone, Copy)]
pub(crate) struct How {
    pub p: &'static Plan,
    pub cpu: Cpu,
    memory: Memory,
}
impl How {
    /// Outside the tests the only way to these choices is `How::new`, which runs the self-test.
    #[cfg(test)]
    pub(crate) fn untested(p: &'static Plan, o: crate::Options) -> How {
        How { p, cpu: Cpu::new(o.backend), memory: o.memory }
    }
    /// Zeroed memory for one step.
    pub(crate) fn scratch<T: Pod>(self, len: usize) -> Result<Buf<T>, Error> {
        Buf::new(len, self.memory, Keep::ZeroInChild)
    }
    /// Zeroed memory that outlives the call.
    pub(crate) fn kept<T: Pod>(self, len: usize) -> Result<Buf<T>, Error> {
        Buf::new(len, self.memory, Keep::AcrossFork)
    }
}

/// All ones if the strings differ, else zero.
#[inline(never)]
pub(crate) fn differ(a: &[u8], b: &[u8]) -> u8 {
    assert!(a.len() == b.len());
    let any = a.iter().zip(b).fold(0, |any, (a, b)| any | (a ^ b));
    (((any as u32 ^ opaque_zero()).wrapping_neg() >> 8) ^ opaque_zero()) as u8
}
