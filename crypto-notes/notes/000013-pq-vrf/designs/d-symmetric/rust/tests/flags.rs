//! The calls on secrets run under `set_flags!`.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "../../../../code/flags.rs"]
mod flags;

use ascon_vrf::{Params, SecretKey};

#[test]
fn calls_on_secrets_set_the_flags() {
    let key = SecretKey::from_bytes(&[1; SecretKey::BYTES]);
    assert!(flags::set_in(|| key.prove(Params::Fast, b"input")));
}
