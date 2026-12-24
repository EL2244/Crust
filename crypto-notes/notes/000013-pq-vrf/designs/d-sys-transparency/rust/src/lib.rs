//! The alternating Ascon VRF: a post-quantum VRF for key transparency, whose key can be rotated.
//!
//! A label is a keyed permutation of the hashed input. So a new label depends only on the old label
//! and the two keys, and one sumcheck shows an auditor that a whole list was relabelled correctly.
//! "The design" in these pages is `designs/d-sys-transparency`, sections 2 and 3.
//!
//! **Proving is not constant time**, because the hash reproduces the
//! decimal encoding of the Python reference. The crate's README has the details.
//!
//! ```
//! use std::{fs::File, io::Read};
//!
//! use rotatable_vrf::{CryptoRng, Error, KeySize, Label, Parity, Rotation, Rotator, SecretKey};
//!
//! // The caller supplies all randomness.
//! struct OsRng;
//!
//! impl CryptoRng for OsRng {
//!     fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
//!         File::open("/dev/urandom")
//!             .and_then(|mut file| file.read_exact(bytes))
//!             .map_err(|error| Error::Randomness(error.kind()))
//!     }
//! }
//!
//! // The server proves a label to a client.
//! let old_key = SecretKey::generate(KeySize::Bits136, Parity::Even, &mut OsRng)?;
//! let proof = old_key.prove(&["alice"], &mut OsRng)?;
//! let labels = old_key.public_key().verify(&["alice"], &proof)?;
//! assert_eq!(labels, [old_key.label("alice")]);
//!
//! // It moves a shard of labels to the next key.
//! let names = (0..Rotation::MIN_SHARD).map(|i| format!("user {i}"));
//! let old: Vec<Label> = names.map(|name| old_key.label(name)).collect();
//! let new_key = old_key.generate_next(&mut OsRng)?;
//! let mut rotator = Rotator::new(&old_key, &new_key)?;
//! let new: Vec<Label> = old.iter().map(|label| rotator.relabel(label)).collect();
//! let proof = rotator.prove(&old, &new, &mut OsRng)?;
//! assert_eq!(new[7], new_key.label("user 7"));
//!
//! // An auditor checks that without the names.
//! Rotation::new(old_key.public_key(), new_key.public_key())?.verify(&old, &new, &proof)?;
//! # Ok::<(), Error>(())
//! ```

// The scheme.
mod direct;
mod keys;
mod rotation;

// Its cipher and its two proof systems.
mod ascon;
mod list;
mod vole;

// Support.
mod arch;
mod bits;
mod error;
mod field;
mod hash;
mod rng;

#[cfg(test)]
#[path = "../tests/os/mod.rs"]
mod os;
#[cfg(test)]
#[path = "../tests/vectors/mod.rs"]
mod vectors;

pub use ascon::KeySize;
pub use direct::{DirectProof, KeyProof};
pub use error::Error;
pub use keys::{Label, Parity, PublicKey, SecretKey};
#[cfg(test)]
use os::OsRng;
pub use rng::CryptoRng;
pub use rotation::{Rotation, RotationProof, Rotator};

#[cfg(test)]
#[path = "../../../../code/dropped.rs"]
mod after_drop;
