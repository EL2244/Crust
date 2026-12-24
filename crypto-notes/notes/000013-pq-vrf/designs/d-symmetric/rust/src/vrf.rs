//! The common frame (design, §1). On input `x` the owner of the key `k` computes
//!
//! ```text
//! h = H(pk, x),    y = F(k, h),    output = H'(pk, x, y)
//! ```
//!
//! and sends the value `y` with a proof that one `k` fits both `pk` and `y`.

use std::{fmt, slice};

use vrf_primitives::secret::erase;

use crate::ascon::{Key, KeyCommitment, Statement};
use crate::{Error, Params, Proof, lean, oracle};

/// A 136-bit secret, with the public key that it opens. It is erased when it is dropped.
#[derive(Clone)]
pub struct SecretKey {
    key: Key,
    public_key: PublicKey,
}

impl SecretKey {
    /// The length of the encoding, which is the 16-byte public seed followed by the secret.
    pub const BYTES: usize = KeyCommitment::SEED_BYTES + Key::BYTES;

    /// Generates a key from uniformly random bytes, or restores one from [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8; Self::BYTES]) -> Self {
        let mut seed = [0; KeyCommitment::SEED_BYTES];
        seed.copy_from_slice(&bytes[..KeyCommitment::SEED_BYTES]);
        let mut key = [0; Key::BYTES];
        key.copy_from_slice(&bytes[KeyCommitment::SEED_BYTES..]);
        let key = Key::from_bytes(&key);
        let public_key = PublicKey(KeyCommitment::new(&seed, key));
        Self { key, public_key }
    }

    /// Encodes the key.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        bytes[..KeyCommitment::SEED_BYTES].copy_from_slice(self.public_key.0.seed());
        bytes[KeyCommitment::SEED_BYTES..].copy_from_slice(&self.key.to_bytes());
        bytes
    }

    /// The public key that verifies this key's proofs.
    pub fn public_key(&self) -> PublicKey {
        self.public_key
    }

    /// Computes the output without a proof.
    pub fn evaluate(&self, input: &[u8]) -> Output {
        Output::of(&Statement::evaluate(self.public_key.0, input, self.key))
    }

    /// Computes the output with its proof. The prover is deterministic.
    #[inline(never)]
    pub fn prove(&self, params: Params, input: &[u8]) -> (Output, Proof) {
        vrf_primitives::set_flags!();
        let statement = Statement::evaluate(self.public_key.0, input, self.key);
        let proof = lean::prove(params, &statement, &statement.witness(self.key));
        (Output::of(&statement), proof)
    }

    fn erase(&mut self) {
        erase(slice::from_mut(&mut self.key.k1));
        erase(slice::from_mut(&mut self.key.k2));
        erase(slice::from_mut(&mut self.key.k3));
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.erase();
    }
}

impl TryFrom<&[u8]> for SecretKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        Ok(Self::from_bytes(&exact_length(bytes)?))
    }
}

impl fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretKey")
            .field("public_key", &self.public_key)
            .finish_non_exhaustive()
    }
}

/// A seed with a commitment to the secret, which binds even a dishonest owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PublicKey(KeyCommitment);

impl PublicKey {
    /// The length of the encoding.
    pub const BYTES: usize = KeyCommitment::BYTES;

    /// Decodes a key. No validation is needed, since a key that nothing opens has no proofs.
    pub fn from_bytes(bytes: &[u8; Self::BYTES]) -> Self {
        Self(KeyCommitment(*bytes))
    }

    /// Encodes the key.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        self.0.0
    }

    /// Checks a proof for `input`, and returns the output that it proves.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidProof`] if the proof does not hold.
    pub fn verify(&self, input: &[u8], proof: &Proof) -> Result<Output, Error> {
        let statement = Statement {
            commitment: self.0,
            input,
            value: proof.value(),
        };
        lean::verify(&statement, proof)?;
        Ok(Output::of(&statement))
    }
}

impl TryFrom<&[u8]> for PublicKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        Ok(Self::from_bytes(&exact_length(bytes)?))
    }
}

/// The VRF's output, which does not depend on the proof's [`Params`].
///
/// Comparing two outputs takes variable time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Output([u8; 32]);

impl Output {
    fn of(statement: &Statement) -> Self {
        let key = &statement.commitment.0;
        Self(oracle::output(key, statement.input, &statement.value))
    }

    /// The pseudorandom bytes.
    pub fn to_bytes(&self) -> [u8; 32] {
        self.0
    }
}

fn exact_length<const N: usize>(bytes: &[u8]) -> Result<[u8; N], Error> {
    if bytes.len() != N {
        return Err(Error::Length {
            expected: N,
            actual: bytes.len(),
        });
    }
    let mut array = [0; N];
    array.copy_from_slice(bytes);
    Ok(array)
}

#[cfg(test)]
mod tests {
    use std::hash::{BuildHasher, RandomState};

    use super::*;

    #[test]
    fn secret_key_is_erased() {
        let mut key = SecretKey::from_bytes(&[0xa5; SecretKey::BYTES]);
        key.erase();
        assert_eq!(key.key.to_bytes(), [0; Key::BYTES]);
    }

    #[test]
    fn value_and_output_each_read_the_last_byte_of_a_long_input() {
        let key = SecretKey::from_bytes(&[3; SecretKey::BYTES]);
        let inputs = [0, 1].map(|last| [&[0; 100_000][..], &[last]].concat());
        let [first, mut second] =
            [0, 1].map(|i| Statement::evaluate(key.public_key.0, &inputs[i], key.key));
        assert_ne!(first.value, second.value);
        second.value = first.value;
        assert_ne!(Output::of(&first), Output::of(&second));
    }

    #[test]
    fn outputs_that_differ_in_one_byte_are_unequal_and_hash_apart() {
        let (output, hasher) = (Output([7; 32]), RandomState::new());
        assert_eq!(hasher.hash_one(output), hasher.hash_one(Output([7; 32])));
        for byte in 0..32 {
            let mut other = output;
            other.0[byte] ^= 1;
            assert_ne!(other, output);
            assert_ne!(hasher.hash_one(other), hasher.hash_one(output));
        }
    }

    #[test]
    fn a_drop_erases() {
        let key = SecretKey::from_bytes(&[0xa5; SecretKey::BYTES]);
        assert!(crate::after_drop::zero(key, |key| slice::from_ref(
            &key.key.k1
        )));
    }
}
