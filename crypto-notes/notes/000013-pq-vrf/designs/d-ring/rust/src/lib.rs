//! A post-quantum ring VRF from Ascon, with 4,428-byte proofs for 1,024 keys.
//!
//! A proof shows that an output belongs to some key in a ring, and signs a
//! message. The output depends only on the key and the input, so it also serves
//! as a scoped nullifier.
//!
//! ```
//! use ascon_ring_vrf::{COIN_BYTES, Proof, PublicKey, RING_SIZE, Ring, SecretKey, Statement, Suite};
//!
//! # let (random_bytes, coins) = ([7; SecretKey::BYTES], [8; COIN_BYTES]);
//! # let mut members = [PublicKey::from_bytes(&[9; PublicKey::BYTES]); RING_SIZE];
//! let key = SecretKey::from_bytes(&random_bytes);
//! members[5] = key.public_key();
//! let statement = Statement {
//!     suite: Suite::Shake,
//!     ring: &Ring::new(&members)?,
//!     input: b"ballot 7",
//!     message: b"yes",
//! };
//!
//! // The coins are fresh random bytes.
//! let bytes = key.prove(&statement, &coins)?.to_bytes();
//!
//! let output = Proof::from_bytes(&bytes)?.verify(&statement)?;
//! assert_eq!(output, key.evaluate(b"ballot 7"));
//! # Ok::<(), ascon_ring_vrf::Error>(())
//! ```
//!
//! In these comments "the design" is `designs/d-ring/README.md`, and "the
//! protocol" is section 1 of `designs/d-symmetric/proofs.md`.

#![deny(unsafe_code)]
#![warn(missing_docs, clippy::undocumented_unsafe_blocks)]

mod backend;
mod circuit;
mod error;
mod function;
mod keys;
mod oracle;
mod params;
mod primitives;
mod proof;
mod ring;
mod voleith;

pub use error::Error;
pub use keys::{Output, PublicKey, SecretKey};
pub use params::{COIN_BYTES, RING_SIZE, Suite};
pub use proof::{Proof, Statement};
pub use ring::Ring;

#[cfg(test)]
#[path = "../../../../code/dropped.rs"]
mod after_drop;
