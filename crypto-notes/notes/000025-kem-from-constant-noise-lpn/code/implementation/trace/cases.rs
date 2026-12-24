//! The cases that trace/run.sh compares, on the toy parameters. Each runs in a process of its own.

use crate::kem::{self, CT_HEADER};
use crate::params::Params;
use std::ffi::{c_char, CStr};
use std::hint::black_box;

extern "C" {
    fn trace_begin();
    fn trace_end(name: *const c_char);
}

#[inline(never)]
fn traced<T>(name: &CStr, f: impl FnOnce() -> T) -> T {
    // SAFETY: both functions are in main.c, and touch only its counters and the string.
    unsafe { trace_begin() };
    let result = black_box(f)();
    let result = black_box(result);
    unsafe { trace_end(name.as_ptr()) };
    result
}

#[no_mangle]
pub extern "C" fn run_case(case: u64) {
    let params = Params::toy();

    // Gen and Encaps, on secrets that differ from case to case.
    let recipient = traced(c"Gen", || kem::generate(&params, &[case + 10; 8]));
    traced(c"Encaps", || kem::encapsulate(&params, &recipient.pk, &[case; 8])).unwrap();

    // Decaps, on one ciphertext that is intact, altered in various places, or given to the wrong
    // key. The string r0 stays the same, because it is public and determines addresses.
    let pk = kem::generate(&params, &[1; 8]).pk;
    let (mut ct, _) = kem::encapsulate(&params, &pk, &[5; 8]).unwrap();
    match case {
        1 => *ct.last_mut().unwrap() ^= 1,
        2 => ct[CT_HEADER..].fill(0),
        3 => ct[CT_HEADER..].fill(255),
        4 => ct[0] ^= 1,
        5 => ct[32] ^= 1,
        6 => ct[CT_HEADER - 1] ^= 1,
        _ => (),
    }
    let recipient = kem::generate(&params, &[1 + (case == 7) as u64; 8]);
    let (_, accepted) = traced(c"Decaps", || kem::decrypt_and_check(&params, &recipient, &ct));
    assert_eq!(accepted, case == 0);

    // Two deliberate leaks, which the comparison must notice.
    let table = black_box([0u8; 8]);
    traced(c"leaky-address", || table[case as usize % 8]);
    traced(c"leaky-branch", || (0..case).map(black_box).sum::<u64>());
}
