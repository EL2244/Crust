//! Under any well-formed terms and rate, the verifier accepts the owner's first wins with the owner's outputs.
#![no_main]

use table_vrf::lottery::{Account, Beacons, Rate, SecretKey, Shape, Terms};
use table_vrf::{SLOTS, Seed};

static BEACONS: [[u8; 32]; 4096] = [[2; 32]; 4096];

libfuzzer_sys::fuzz_target!(|input: [u32; 8]| {
    let [window_slots, epoch_slots, positions, chains, a, b, c, d] = input;
    let [window_slots, epoch_slots, chains] = [window_slots, epoch_slots, chains].map(|x| 1u32.checked_shl(x).unwrap_or(x));
    let shape = Shape { window_slots, epoch_slots, positions, chains };
    let (Ok(cap), Ok(rate)) = (Rate::new(a, b), Rate::new(c, d)) else { return };
    let Ok(terms) = Terms::new(shape, cap) else { return };
    if SLOTS / window_slots * positions > 4096 {
        return; // A larger key takes too long.
    }
    let beacons = Beacons::starting_at(0, &BEACONS);
    let mut key = SecretKey::generate(Seed::from_bytes(&[1; 32]), terms, Account([3; 32]));
    for _ in 0..4 {
        let Ok(Some(candidate)) = key.next_candidate(beacons) else { return };
        if let Ok(Some((output, ticket))) = candidate.claim(rate) {
            assert_eq!(key.public_key().verify(candidate.slot(), rate, beacons, &ticket), Ok(output));
        }
    }
});
