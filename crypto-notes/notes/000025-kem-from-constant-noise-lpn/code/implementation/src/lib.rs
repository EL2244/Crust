//! Key encapsulation from constant-noise LPN and syndrome decoding.
//!
//! ```no_run
//! use constant_noise_kem::{encapsulate, SecretKey};
//!
//! let secret_key = SecretKey::generate();
//! let (ciphertext, sent) = encapsulate(secret_key.public_key()).unwrap();
//! let received = secret_key.decapsulate(&ciphertext).unwrap();
//! assert_eq!(sent.as_bytes(), received.as_bytes());
//! ```

#![feature(portable_simd)]

#[cfg(not(all(target_feature = "avx512bw", target_feature = "pclmulqdq")))]
compile_error!("this crate needs AVX-512 (F and BW) and carry-less multiplication");

mod code;
mod compress;
mod kem;
mod oblivious;
mod params;
mod secret;
mod shake;

#[cfg(test)]
mod tests;
#[cfg(trace)]
#[path = "../trace/cases.rs"]
mod trace;

use params::Params;
use secret::{fresh_words, with_clean_stack, Secret};
use shake::{to_words, write_bytes};

/// A shared key of 32 bytes, which is erased when it is dropped.
pub struct SharedKey(Secret<u8>);

impl SharedKey {
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// A secret key, with the secret sets and the public key that it expands to.
///
/// There is no way to load a stored public key beside it. An attacker who could replace that
/// copy could learn the secret sets.
pub struct SecretKey {
    bytes: Secret<u8>,
    recipient: kem::Recipient,
}

impl SecretKey {
    /// Draws a new key from the operating system's generator.
    pub fn generate() -> Self {
        with_clean_stack(|| Self::expand(&fresh_words()))
    }

    pub fn from_bytes(bytes: &[u8; 64]) -> Self {
        with_clean_stack(|| Self::expand(&to_words(bytes)))
    }

    fn expand(sk: &[u64; 8]) -> Self {
        Self { bytes: secret_bytes(sk), recipient: kem::generate(&Params::full(), sk) }
    }

    /// The 64 bytes to store.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn public_key(&self) -> &[u8] {
        &self.recipient.pk
    }

    /// The shared key of a ciphertext, or `None` if the ciphertext is rejected.
    pub fn decapsulate(&self, ciphertext: &[u8]) -> Option<SharedKey> {
        with_clean_stack(|| {
            let key = kem::decapsulate(&Params::full(), &self.recipient, ciphertext)?;
            Some(SharedKey(secret_bytes(&key)))
        })
    }
}

/// A new ciphertext and its shared key.
///
/// The result is `None` if the public key has the wrong length or label, or if the compression
/// aborts, which has probability below 2^-131.
pub fn encapsulate(public_key: &[u8]) -> Option<(Vec<u8>, SharedKey)> {
    with_clean_stack(|| {
        let (ciphertext, key) = kem::encapsulate(&Params::full(), public_key, &fresh_words())?;
        Some((ciphertext, SharedKey(secret_bytes(&key))))
    })
}

fn secret_bytes(words: &[u64]) -> Secret<u8> {
    let mut bytes = Secret::zeros(8 * words.len());
    write_bytes(words, &mut bytes);
    bytes
}
