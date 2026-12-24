//! The calls on secrets run under `set_flags!`.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "../../../../code/flags.rs"]
mod flags;

use ascon_ring_vrf::{COIN_BYTES, RING_SIZE, Ring, SecretKey, Statement, Suite};

#[test]
fn calls_on_secrets_set_the_flags() {
    let key = SecretKey::from_bytes(&[1; SecretKey::BYTES]);
    let statement = Statement {
        suite: Suite::Aes,
        ring: &Ring::new(&[key.public_key(); RING_SIZE]).unwrap(),
        input: b"input",
        message: b"message",
    };
    // This call is so short that many samples fall between calls.
    assert!(flags::samples(|| SecretKey::from_bytes(&[1; SecretKey::BYTES]))[1] > 0);
    assert!(flags::set_in(|| key.prove(&statement, &[2; COIN_BYTES])));
}
