//! The keyed permutation E of the design's section 3, in three forms.
//!
//! This module evaluates it. [`circuit`] gives it as a Boolean circuit for the list proof, and
//! [`constraints`] as equations of degree 9 for VOLE-in-the-head.

pub mod circuit;
pub mod constraints;

use vrf_primitives::ascon::{ROUNDS, State};
use vrf_primitives::secret;

use crate::Error;
use crate::field::Gf320;

/// The length of the Ascon key, which also decides where it enters the permutation P.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeySize {
    /// `E_k(h) = P(h + (0, k1, k2, 0, 0)) + Λ(0, 0, 0, k1, k2)`. The design's tables use this
    /// form, but its key can be searched in about 2^138 gates with free memory, which misses
    /// category 1's target of 2^143.
    Bits128,
    /// `E_k(h) = P(h + (k1, 0, k3, 0, k2)) + Λ(0, 0, 0, k1, k2)`, with one more byte k3. This is
    /// the design's form for category 1.
    Bits136,
}

impl KeySize {
    pub(crate) fn bits(self) -> usize {
        match self {
            Self::Bits128 => 128,
            Self::Bits136 => 136,
        }
    }

    /// The lanes to which k1, k2 and k3 are added before the first round. A 128-bit key has k3 = 0.
    fn input_lanes(self) -> [usize; 3] {
        match self {
            Self::Bits128 => [1, 2, 0],
            Self::Bits136 => [0, 4, 2],
        }
    }
}

/// A key of E, which is erased when it is dropped.
pub struct Key {
    size: KeySize,
    /// The words k1, k2 and k3.
    pub(crate) words: [u64; 3],
}

impl Key {
    pub fn from_bytes(size: KeySize, bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != size.bits() / 8 {
            return Err(Error::BadLength);
        }
        let mut words = [0; 3];
        for i in 0..bytes.len() {
            words[i / 8] |= (bytes[i] as u64) << (8 * (i % 8));
        }
        Ok(Self { size, words })
    }

    fn input_mask(&self) -> Gf320 {
        let lanes = self.size.input_lanes();
        let mut mask = [0; 5];
        for i in 0..3 {
            mask[lanes[i]] = self.words[i];
        }
        Gf320(mask)
    }

    /// k1 and k2 are added to the last two lanes before the last linear layer.
    fn output_mask(&self) -> Gf320 {
        let mut mask = State([0, 0, 0, self.words[0], self.words[1]]);
        mask.linear();
        Gf320(mask.0)
    }

    /// The state after some rounds.
    fn rounds(&self, input: Gf320, count: usize) -> Gf320 {
        let state = State(input.add(self.input_mask()).0);
        Gf320(state.forwards(0, count).0)
    }

    pub fn encrypt(&self, input: Gf320) -> Gf320 {
        self.rounds(input, ROUNDS).add(self.output_mask())
    }

    pub fn decrypt(&self, output: Gf320) -> Gf320 {
        let state = State(output.add(self.output_mask()).0);
        Gf320(state.backwards(0, ROUNDS).0).add(self.input_mask())
    }

    fn erase(&mut self) {
        secret::erase(&mut self.words);
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        self.erase();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_is_erased() -> Result<(), Error> {
        let mut key = Key::from_bytes(KeySize::Bits136, &[0xff; 17])?;
        key.erase();
        assert_eq!(key.words, [0; 3]);
        Ok(())
    }

    #[test]
    fn a_drop_erases() {
        let key = Key::from_bytes(KeySize::Bits136, &[0xff; 17]).unwrap();
        assert!(crate::after_drop::zero(key, |key| &key.words));
    }

    #[test]
    fn keys_of_other_lengths_are_refused() {
        for length in [16, 18] {
            assert!(Key::from_bytes(KeySize::Bits136, &vec![0; length]).is_err());
        }
    }
}
