//! Ascon's state (NIST SP 800-232) and its encoding. The rounds are those of `vrf-primitives`,
//! which counts them from 0, while the design counts from 1.

pub use vrf_primitives::ascon::State;

use crate::primitives::bits::load;

pub const STATE_BITS: usize = 320;
pub const STATE_BYTES: usize = STATE_BITS / 8;

/// The state whose encoding starts at place `at`.
pub fn load_state(bytes: &[u8], at: usize) -> State<u64> {
    let mut lanes = [0; 5];
    for i in 0..5 {
        lanes[i] = load(bytes, at + 8 * i, 8) as u64;
    }
    State(lanes)
}

pub fn state_bytes(state: &State<u64>) -> [u8; STATE_BYTES] {
    let mut bytes = [0; STATE_BYTES];
    for i in 0..STATE_BYTES {
        bytes[i] = (state.0[i / 8] >> (8 * (i % 8))) as u8;
    }
    bytes
}
