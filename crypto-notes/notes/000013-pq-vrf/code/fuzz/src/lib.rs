//! What the targets share. Most of them read their input as edits of an honest message, so that
//! a run gets past the checks of length and form and reaches the verifier.

use rotatable_vrf::{CryptoRng, Error};
use vrf_primitives::keccak::{Stream, Xof};

/// The message after the edits. An edit is a place in three bytes and a byte that is xored into the byte there.
/// With the byte 0, the message is cut or extended to the place.
pub fn edited(honest: &[u8], edits: &[u8]) -> Vec<u8> {
    let mut bytes = honest.to_vec();
    for &[a, b, c, change] in edits.as_chunks().0 {
        let place = u32::from_le_bytes([a, b, c, 0]) as usize;
        if change == 0 || bytes.is_empty() {
            bytes.resize(place % (2 * honest.len() + 1), 0);
        } else {
            let place = place % bytes.len();
            bytes[place] ^= change;
        }
    }
    bytes
}

/// The case that the first byte chooses, and the other bytes.
pub fn chosen<'a, 'b, T>(cases: &'a [T], input: &'b [u8]) -> (&'a T, &'b [u8]) {
    let (first, rest) = input.split_first().unwrap_or((&0, &[]));
    (&cases[*first as usize % cases.len()], rest)
}

/// A number in four bytes, and the other bytes.
pub fn number(bytes: &[u8]) -> Option<(u32, &[u8])> {
    bytes.split_first_chunk().map(|(number, rest)| (u32::from_le_bytes(*number), rest))
}

/// Fixed coins.
pub struct Coins(Stream);

impl Coins {
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self(Xof::shake128().finish())
    }
}

impl CryptoRng for Coins {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
        self.0.squeeze(bytes);
        Ok(())
    }
}
