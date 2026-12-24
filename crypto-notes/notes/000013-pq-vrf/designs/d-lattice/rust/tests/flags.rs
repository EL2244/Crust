//! The calls on secrets run under `set_flags!`.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "../../../../code/flags.rs"]
mod flags;

use lattice_vrf::SecretKey;

#[test]
fn calls_on_secrets_set_the_flags() {
    let key = SecretKey::from_seed(&[1; 32]);
    assert!(flags::set_in(|| SecretKey::from_seed(&[1; 32])));
    assert!(flags::set_in(|| key.evaluate(b"input")));
    assert!(flags::set_in(|| key.prove(b"input", &[2; 32])));
}
