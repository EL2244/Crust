//! Keys and outputs.

use std::{fmt, slice};

use vrf_primitives::ascon::State;
use vrf_primitives::secret::erase;

use crate::circuit::Witness;
use crate::function::Key;
use crate::params::Lanes;
use crate::primitives::bits;
use crate::{COIN_BYTES, Error, Proof, Statement, oracle, voleith};

/// A secret key, which is erased when it is dropped.
#[derive(Clone)]
pub struct SecretKey(Key);

impl SecretKey {
    /// The length of the encoding.
    pub const BYTES: usize = 20;

    /// Generates a key from uniformly random bytes, or restores one from [`Self::to_bytes`].
    #[inline(never)]
    pub fn from_bytes(bytes: &[u8; Self::BYTES]) -> Self {
        vrf_primitives::set_flags!();
        Self(Key {
            k1: bits::read(bytes, 0, 64),
            k2: bits::read(bytes, 64, 64),
            k3: bits::read(bytes, 128, 32),
        })
    }

    /// Encodes the key.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        bits::write(&mut bytes, 0, 64, self.0.k1);
        bits::write(&mut bytes, 64, 64, self.0.k2);
        bits::write(&mut bytes, 128, 32, self.0.k3);
        bytes
    }

    /// Computes the public key.
    pub fn public_key(&self) -> PublicKey {
        PublicKey(self.0.apply(&State(oracle::key_point())).0)
    }

    /// Computes the output on `input`, without a proof.
    pub fn evaluate(&self, input: &[u8]) -> Output {
        Output(oracle::output(input, &self.value(input)))
    }

    /// The value v.
    fn value(&self, input: &[u8]) -> Lanes {
        self.0.apply(&State(oracle::input_point(input))).0
    }

    /// Proves that this key's output belongs to a member of the statement's ring.
    ///
    /// The coins must be uniform, secret and used once. **A proof and its coins
    /// together reveal the key.**
    ///
    /// # Errors
    ///
    /// Fails if the key is not in the ring, or if no counter gives a challenge.
    #[inline(never)]
    pub fn prove(
        &self,
        statement: &Statement<'_>,
        coins: &[u8; COIN_BYTES],
    ) -> Result<Proof, Error> {
        vrf_primitives::set_flags!();
        let selector = statement.ring.selector_for(&self.public_key())?;
        let value = self.value(statement.input);
        let witness = Witness::new(&self.0, statement.input, selector);
        voleith::prove(statement, &value, &witness, coins)
    }

    fn erase(&mut self) {
        erase(slice::from_mut(&mut self.0));
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.erase();
    }
}

impl fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretKey").finish_non_exhaustive()
    }
}

/// A public key. Comparing two with `==` does not take constant time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PublicKey(pub(crate) Lanes);

impl PublicKey {
    /// The length of the encoding.
    pub const BYTES: usize = 40;

    /// Decodes a key. Every string is permitted.
    pub fn from_bytes(bytes: &[u8; Self::BYTES]) -> Self {
        Self(bits::read_words(bytes, 0))
    }

    /// Encodes the key.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        bits::write_words(&mut bytes, 0, &self.0);
        bytes
    }
}

/// An output of the VRF. Comparing two with `==` does not take constant time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Output(pub(crate) [u8; 32]);

impl Output {
    /// The output's bytes.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn secret_key_is_erased() {
        let mut key = SecretKey::from_bytes(&[0xff; SecretKey::BYTES]);
        key.erase();
        assert_eq!((key.0.k1, key.0.k2, key.0.k3), (0, 0, 0));
    }

    #[test]
    fn outputs_that_differ_in_one_byte_are_unequal() {
        for i in 0..32 {
            let mut other = [0; 32];
            other[i] = 1;
            assert_ne!(Output(other), Output([0; 32]));
        }
    }

    #[test]
    fn a_drop_erases() {
        let key = SecretKey::from_bytes(&[0xff; SecretKey::BYTES]);
        assert!(crate::after_drop::zero(key, |key| slice::from_ref(&key.0)));
    }
}
