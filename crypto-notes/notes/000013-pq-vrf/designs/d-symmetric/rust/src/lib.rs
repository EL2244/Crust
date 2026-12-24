//! The Ascon VRF: a post-quantum verifiable random function with 56-byte public keys and
//! 3,464-byte proofs.
//!
//! Its pseudorandomness rests on a new mode of Ascon that has had
//! only our own cryptanalysis.
//!
//! ```
//! use ascon_vrf::{Params, Proof, PublicKey, SecretKey};
//!
//! # let random_bytes = [7; SecretKey::BYTES];
//! let secret_key = SecretKey::from_bytes(&random_bytes);
//! let (output, proof) = secret_key.prove(Params::Recommended, b"an input");
//! let (key_bytes, proof_bytes) = (secret_key.public_key().to_bytes(), proof.to_bytes());
//!
//! let proof = Proof::from_bytes(Params::Recommended, &proof_bytes)?;
//! assert_eq!(PublicKey::from_bytes(&key_bytes).verify(b"an input", &proof)?, output);
//! # Ok::<(), ascon_vrf::Error>(())
//! ```
//!
//! # Layout
//!
//! Throughout the crate, "the design" is the `README.md` of the parent folder, and `proofs.md` lies
//! beside it.
//!
//! | Module       | Design | Contents                                                     |
//! |--------------|--------|--------------------------------------------------------------|
//! | `vrf`        | §1     | Keys and outputs                                             |
//! | `lean`       | §2     | The VOLE-in-the-head proof, with AES trees and residue masks |
//! | `ascon`      | §3     | The function, the self-binding key and their constraints     |
//! | `oracle`     |        | Every call to SHAKE and AES, with the domain separation      |
//! | `primitives` |        | Blocks, bits and GF(2^128)                                   |

mod ascon;
mod error;
mod lean;
mod oracle;
mod primitives;
mod vrf;

pub use error::Error;
pub use lean::{Params, Proof};
pub use primitives::BACKEND;
pub use vrf::{Output, PublicKey, SecretKey};

#[cfg(test)]
#[path = "../../../../code/dropped.rs"]
mod after_drop;
