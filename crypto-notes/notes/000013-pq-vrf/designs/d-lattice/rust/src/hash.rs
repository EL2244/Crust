//! The two families of random oracles, XOF and H, and their tags (SPEC.md §2).
//!
//! All hashing is in this module.

use vrf_primitives::keccak::{self, Xof};

const NAME: [u8; 9] = *b"FanOutVRF";
const CATEGORY: u8 = 1;

// The tags of XOF. The last is reserved for H.
pub const SHARED_MATRIX: u8 = 0;
pub const SECRETS: u8 = 1;
pub const BINDING_MATRIX: u8 = 2;
const KEYED: u8 = 3;

// The tags of H.
pub const INPUT: u8 = 0;
pub const CHALLENGE: u8 = 1;
pub const OUTPUT: u8 = 2;
pub const COINS: u8 = 3;

/// An endless stream of bytes.
pub struct Stream(keccak::Stream);

impl Stream {
    /// Fills `out` with the next bytes.
    #[inline]
    pub fn fill(&mut self, out: &mut [u8]) {
        self.0.squeeze(out);
    }
}

fn sponge(tag: u8) -> Xof {
    Xof::shake128().with(&NAME).with(&[CATEGORY, tag])
}

/// XOF(tag, data).
pub fn xof(tag: u8, data: &[u8]) -> Stream {
    Stream(sponge(tag).with(data).finish())
}

/// The sponge of H after the public key, which is too long to absorb for every call.
#[derive(Clone)]
pub struct KeyHash(Xof);

impl KeyHash {
    pub fn new(public_key: &[u8]) -> Self {
        Self(sponge(KEYED).with(public_key))
    }

    pub fn with_input(&self, input: &[u8]) -> InputHash {
        let length = (input.len() as u64).to_le_bytes();
        InputHash(self.0.clone().with(&length).with(input))
    }
}

/// H, for one public key and one input.
pub struct InputHash(Xof);

impl InputHash {
    /// H(tag, data).
    pub fn stream(&self, tag: u8, data: &[u8]) -> Stream {
        Stream(self.0.clone().with(&[tag]).with(data).finish())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn first_bytes(mut stream: Stream) -> [u8; 32] {
        let mut bytes = [0; 32];
        stream.fill(&mut bytes);
        bytes
    }

    /// The inputs of the test vectors are short, so they reach only the first byte of the length.
    #[test]
    fn streams_are_shake128_of_the_specified_strings() {
        let plain = |parts: &[&[u8]]| Xof::shake128().with(&parts.concat()).finish().read::<32>();
        assert_eq!(first_bytes(xof(2, b"data")), plain(&[b"FanOutVRF\x01\x02data"]));
        for length in [0usize, 255, 256, 65_535, 65_536, (1 << 24) + 1] {
            let input = vec![7; length];
            let ours = KeyHash::new(b"key").with_input(&input).stream(1, b"data");
            let encoded = (length as u64).to_le_bytes();
            assert_eq!(first_bytes(ours), plain(&[b"FanOutVRF\x01\x03key", &encoded, &input, b"\x01data"]));
        }
    }
}
