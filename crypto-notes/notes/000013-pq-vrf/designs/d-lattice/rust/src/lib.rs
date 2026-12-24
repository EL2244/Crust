//! The lattice VRF: a verifiable random function from module-LWE, with proofs of about 886 bytes
//! and a public key of 323 kB.
//!
//! The parameters are at category 1. Comments refer to SPEC.md, which
//! fixes every byte, and to proofs.md. Both are in the folder above this crate. Where a comment says
//! that code takes constant time, it describes the source. The taint run tests the machine code
//! of two builds, none with AVX-512.
//!
//! ```
//! use lattice_vrf::{Proof, PublicKey, SecretKey};
//!
//! // Both of these should come from the operating system's random generator.
//! let (seed, randomness) = ([7; 32], [9; 32]);
//!
//! let secret = SecretKey::from_seed(&seed);
//! let key_bytes = secret.public_key().as_bytes();
//! let proof_bytes = secret.prove(b"round 1", &randomness)?.to_bytes();
//!
//! let public = PublicKey::from_bytes(key_bytes)?;
//! let proof = Proof::from_bytes(&proof_bytes)?;
//! assert_eq!(public.verify(b"round 1", &proof)?, secret.evaluate(b"round 1"));
//! assert!(public.verify(b"round 2", &proof).is_err());
//! # Ok::<(), lattice_vrf::Error>(())
//! ```
//!
//! # How it works
//!
//! The function hashes its input to a vector b, and rounds ⟨b, k⟩. The owner sends the leading
//! places of that value as a *claim*, and proves that the claim is close. A Schnorr-like test of
//! closeness has one bit of soundness, so it takes 128 long responses. The proof holds just one
//! short response. The public key is a chain of encryptions, each of the next secret under the last,
//! and the verifier uses it to expand that response into all 128.
//!
//! # Reading the source
//!
//! | SPEC.md | Modules | Contents |
//! |-|-|-|
//! | §1 | `params` | the parameters and the shapes of the seven layers |
//! | §2 | `hash`, `sample` | the random oracles, and draws from them |
//! | §3 | `keys` | key generation and parsing |
//! | §4 | `function`, `claim` | Dot, Out, Evaluate and clear claims |
//! | §5 | `expand` | Stretch, Fan and the first message |
//! | §6 | `verify`, `coder` | proofs, Verify and the entropy coder |
//! | §7 | `prove` | Prove, the Gaussian sampler and the walk |
//!
//! The other modules are tools: `ring`, `u256`, `pack`, `ct`, `tables`, `cache`, `error` and `traits`.

#![forbid(unsafe_code)]
#![warn(missing_docs)]

mod cache;
mod claim;
mod coder;
mod ct;
mod error;
mod expand;
mod function;
mod hash;
mod keys;
mod pack;
mod params;
mod prove;
mod ring;
mod sample;
mod tables;
mod traits;
mod u256;
mod verify;

#[cfg(test)]
mod tests;

pub use error::Error;
pub use function::Output;
pub use keys::{PublicKey, SecretKey};
pub use ring::BACKEND;
pub use verify::Proof;

#[cfg(test)]
#[path = "../../../../code/dropped.rs"]
mod after_drop;
