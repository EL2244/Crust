//! SHAKE in two parts against SHAKE in one, Ascon's rounds against their inverses, and products against a loop over bits.
#![no_main]

use vrf_primitives::ascon::{ROUNDS, State};
use vrf_primitives::field::clmul;
use vrf_primitives::keccak::Xof;

libfuzzer_sys::fuzz_target!(|input: (u16, u16, [u64; 5], &[u8])| {
    let (cut, stop, words, data) = input;
    let (head, tail) = data.split_at(usize::from(cut) % (data.len() + 1));
    for start in [Xof::shake128, Xof::shake256] {
        let whole: [u8; 400] = start().with(data).finish().read();
        let (mut parts, mut stream) = ([0; 400], start().with(head).with(tail).finish());
        let (first, second) = parts.split_at_mut(usize::from(stop) % 400);
        stream.squeeze(first);
        second[0] = stream.byte();
        stream.squeeze(&mut second[1..]);
        assert_eq!(parts, whole);
    }
    let (from, to) = (usize::from(cut) % ROUNDS, ROUNDS - usize::from(stop) % 2);
    assert_eq!(State(words).forwards(from, to).backwards(from, to).0, words);
    let product = (0..64).fold(0, |sum, i| sum ^ (u128::from(words[0]) << i) * u128::from(words[1] >> i & 1));
    assert_eq!(clmul(words[0], words[1]), product);
});
