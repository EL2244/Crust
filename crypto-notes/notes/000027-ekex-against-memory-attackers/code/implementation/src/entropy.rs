#![forbid(unsafe_code)]
use crate::{scheme::keccak::xof, sys, Error};

/// A source of fresh randomness. A session takes one draw.
pub trait Entropy {
    /// Fills 'out' with new bytes, or fails; a failure ends the session.
    fn draw(&mut self, out: &mut [u8; 64]) -> Result<(), Error>;
}

/// The hash of 64 bytes from the system and, if the processor has RDSEED, 64 bytes from it. A repeated 8-byte word means a stuck source.
pub struct SystemEntropy;
impl Entropy for SystemEntropy {
    fn draw(&mut self, out: &mut [u8; 64]) -> Result<(), Error> {
        let (mut words, used) = ([0u64; 16], if sys::has_rdseed() { 16 } else { 8 });
        let mut good = sys::system_bytes(out);
        words.iter_mut().zip(out.as_chunks().0).for_each(|(w, x)| *w = u64::from_le_bytes(*x));
        for w in &mut words[8..used] {
            good &= (0..1 << 22).any(|_| sys::rdseed(w));
        }
        good &= distinct(&words[..used]);
        *out = xof(10, &[words.map(u64::to_le_bytes).as_flattened()]);
        sys::wipe(&mut words);
        good.then_some(()).ok_or(Error::Entropy)
    }
}

pub(crate) fn distinct(words: &[u64]) -> bool {
    (0..words.len()).all(|i| !words[..i].contains(&words[i]))
}

/// The fixed inputs of the known-answer vectors.
#[cfg(any(test, feature = "testing"))]
pub struct KnownAnswer(pub crate::Role, pub u8);
#[cfg(any(test, feature = "testing"))]
impl Entropy for KnownAnswer {
    fn draw(&mut self, out: &mut [u8; 64]) -> Result<(), Error> {
        Ok(out.iter_mut().enumerate().for_each(|(i, x)| *x = (128 * self.0 as usize + i + 16 * self.1 as usize) as u8))
    }
}
