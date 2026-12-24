//! The lottery's parsers and verifier, under the three stock terms.
#![no_main]

use std::sync::LazyLock;
use table_vrf::lottery::{Account, Beacons, PublicKey, SecretKey, Terms, Ticket};
use table_vrf::{Seed, Slot};
use vrf_fuzz::{chosen, edited, number};

static BEACONS: [[u8; 32]; 8192] = [[2; 32]; 8192];

/// The key, the slot and the ticket of the second win.
static HONEST: LazyLock<[(Terms, Vec<u8>); 3]> = LazyLock::new(|| {
    [Terms::ONE_BEACON, Terms::PER_SLOT_ONE_CHAIN, Terms::PER_SLOT_EIGHT_CHAINS].map(|terms| {
        let mut key = SecretKey::generate(Seed::from_bytes(&[1; 32]), terms, Account([3; 32]));
        let mut next = || key.next_candidate(Beacons::starting_at(0, &BEACONS)).unwrap().unwrap();
        let (_, win) = (next(), next());
        let ticket = win.claim(terms.cap()).unwrap().unwrap().1;
        (terms, [&key.public_key().to_bytes()[..], &win.slot().index().to_le_bytes(), &ticket.to_bytes()].concat())
    })
});

libfuzzer_sys::fuzz_target!(|input: &[u8]| {
    let ((terms, honest), edits) = chosen(&*HONEST, input);
    let bytes = edited(honest, edits);
    let Some((key, rest)) = bytes.split_at_checked(PublicKey::BYTES) else { return };
    let Some((slot, ticket)) = number(rest) else { return };
    let (Ok(slot), Ok(parsed)) = (Slot::new(slot), Ticket::from_bytes(ticket, *terms)) else { return };
    assert_eq!(parsed.to_bytes(), ticket);
    let verifier = PublicKey::from_bytes(key, *terms, Account([3; 32])).unwrap();
    let accepted = verifier.verify(slot, terms.cap(), Beacons::starting_at(0, &BEACONS), &parsed).is_ok();
    assert!(accepted == (bytes == *honest) || !honest.starts_with(key));
});
