//! The operations that have hardware support: an AES round and a product in GF(2^128).
//!
//! The two implementations have the same interface, and one is chosen at compile time.

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "aes",
    target_feature = "pclmulqdq",
    not(feature = "portable")
))]
#[path = "x86.rs"]
mod chosen;

#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "aes",
    target_feature = "pclmulqdq",
    not(feature = "portable")
)))]
#[path = "portable.rs"]
mod chosen;

pub use chosen::{Block, NAME, field_mul};
