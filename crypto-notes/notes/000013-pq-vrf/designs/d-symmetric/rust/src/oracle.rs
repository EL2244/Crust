//! Every call to a hash or a cipher. The design's independent random oracles are SHAKE256 with a
//! one-byte prefix each, except [`digest`], which is eight streams of SHAKE128 with no prefix.

use vrf_primitives::aes::{self, PARALLEL_BLOCKS};
use vrf_primitives::keccak::Xof;
use vrf_primitives::keccak8::{Portable, Xof8};

use crate::primitives::block::Block;

/// AES-128 under one key.
pub type Aes128 = aes::Aes128<Block>;
/// AES-256 under one key.
pub type Aes256 = aes::Aes256<Block>;

fn start(prefix: u8) -> Xof {
    Xof::shake256().with(&[prefix])
}

/// `H(seed)`, the point at which the public key evaluates the permutation.
pub fn key_point(seed: &[u8]) -> [u8; 40] {
    start(b'K').with(seed).finish().read()
}

/// The key that expands to the matrix `M1`.
pub fn first_matrix(seed: &[u8]) -> [u8; 32] {
    start(b'M').with(seed).finish().read()
}

/// The key that expands to the matrix `M2`.
pub fn second_matrix(prefix: &[u8]) -> [u8; 32] {
    start(b'N').with(prefix).finish().read()
}

/// `h = H(pk, x)`.
pub fn input_point(key: &[u8; 56], input: &[u8]) -> [u8; 40] {
    start(b'F').with(key).with(input).finish().read()
}

/// `H'(pk, x, y)`.
pub fn output(key: &[u8; 56], input: &[u8], value: &[u8; 40]) -> [u8; 32] {
    let hash = start(b'O').with(key).with(input).with(value);
    hash.finish().read()
}

pub fn salt(header: &[u8], key: &[u8; 56], input: &[u8], value: &[u8; 40]) -> [u8; 32] {
    let hash = start(b'S').with(header).with(key).with(input).with(value);
    hash.finish().read()
}

pub fn coins(salt: &[u8; 32], offset: &[u8; 16]) -> [u8; 32] {
    start(b'C').with(salt).with(offset).finish().read()
}

/// `sent` is the value, the corrections and the garbled bits.
pub fn first_message(salt: &[u8; 32], digest: &[u8; 256], sent: &[u8]) -> [u8; 32] {
    start(1).with(salt).with(digest).with(sent).finish().read()
}

pub fn second_message(previous: &[u8; 32], message: &[u8]) -> [u8; 32] {
    start(2).with(previous).with(message).finish().read()
}

pub fn third_message(previous: &[u8; 32], message: &[u8]) -> [u8; 32] {
    start(3).with(previous).with(message).finish().read()
}

pub fn challenge(previous: &[u8; 32], counter: &[u8; 4]) -> [u8; 16] {
    start(4).with(previous).with(counter).finish().read()
}

/// Eight SHAKE128 streams, whose inputs and outputs are interleaved in words of eight bytes. The
/// length of `commitments` is a multiple of 64, and each stream gives 32 bytes.
pub fn digest(commitments: &[u8]) -> [u8; 256] {
    let mut streams = Xof8::shake128();
    for stripe in 0..commitments.len() / 64 {
        let mut bytes = [0; 64];
        bytes.copy_from_slice(&commitments[64 * stripe..64 * stripe + 64]);
        streams.absorb_stripe::<Portable>(&bytes);
    }
    let mut streams = streams.finish();
    let mut digest = [0; 256];
    for stripe in 0..4 {
        let bytes = streams.squeeze_stripe::<Portable>();
        digest[64 * stripe..64 * stripe + 64].copy_from_slice(&bytes);
    }
    digest
}

#[inline]
pub fn aes128(key: Block) -> Aes128 {
    aes::aes128(key)
}

#[inline]
pub fn encrypt128(cipher: &Aes128, block: Block) -> Block {
    cipher.encrypt(block)
}

/// Encrypts each block in place.
#[inline]
pub fn encrypt128_all(cipher: &Aes128, blocks: &mut [Block]) {
    let groups = blocks.len() / PARALLEL_BLOCKS;
    for group in 0..groups {
        let first = PARALLEL_BLOCKS * group;
        let mut inputs = [Block::ZERO; PARALLEL_BLOCKS];
        inputs.copy_from_slice(&blocks[first..first + PARALLEL_BLOCKS]);
        let outputs = cipher.encrypt_parallel(inputs);
        blocks[first..first + PARALLEL_BLOCKS].copy_from_slice(&outputs);
    }
    for i in PARALLEL_BLOCKS * groups..blocks.len() {
        blocks[i] = cipher.encrypt(blocks[i]);
    }
}

pub fn aes256(key: &[u8; 32]) -> Aes256 {
    aes::aes256(Block::load(key, 0, 16), Block::load(key, 16, 16))
}

#[inline]
pub fn encrypt256(cipher: &Aes256, block: Block) -> Block {
    cipher.encrypt(block)
}

/// Block `i` is the encryption of `first XOR i`.
#[inline]
pub fn encrypt256_counters(cipher: &Aes256, first: u128) -> [Block; PARALLEL_BLOCKS] {
    cipher.encrypt_counters(Block::new(first))
}

/// Counter mode: block `i` is the encryption of `first XOR i`.
pub fn keystream(cipher: &Aes256, first: u128, len: usize) -> Vec<Block> {
    let mut blocks = vec![Block::ZERO; len];
    cipher.fill(first, &mut blocks);
    blocks
}

#[cfg(test)]
mod tests {
    use super::*;

    fn random(len: usize) -> Vec<u8> {
        let mut bytes = vec![0; len];
        Xof::shake128().with(b"oracle").finish().squeeze(&mut bytes);
        bytes
    }

    /// The words of one of eight interleaved streams.
    fn lane(bytes: &[u8], lane: usize) -> Vec<u8> {
        let words = bytes.chunks(8).skip(lane).step_by(8);
        words.flatten().copied().collect()
    }

    /// A block written as FIPS 197 writes it.
    fn block(bytes: u128) -> Block {
        Block::new(bytes.swap_bytes())
    }

    fn shake<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
        Xof::shake256().with(&parts.concat()).finish().read()
    }

    #[test]
    fn hashes_read_their_prefix_and_all_of_each_argument() {
        let bytes = random(100_200);
        let key: &[u8; 56] = bytes[..56].try_into().unwrap();
        let hash: &[u8; 32] = bytes[56..88].try_into().unwrap();
        let (value, long) = (&[5; 40], &bytes[200..]);
        assert_eq!(key_point(long), shake(&[b"K", long]));
        assert_eq!(first_matrix(long), shake(&[b"M", long]));
        assert_eq!(second_matrix(long), shake(&[b"N", long]));
        assert_eq!(input_point(key, long), shake(&[b"F", key, long]));
        assert_eq!(output(key, long, value), shake(&[b"O", key, long, value]));
        let expected = shake(&[b"S", hash, key, long, value]);
        assert_eq!(salt(hash, key, long, value), expected);
        assert_eq!(coins(hash, &[3; 16]), shake(&[b"C", hash, &[3; 16]]));
        let expected = shake(&[&[1], hash, &[9; 256], long]);
        assert_eq!(first_message(hash, &[9; 256], long), expected);
        assert_eq!(second_message(hash, long), shake(&[&[2], hash, long]));
        assert_eq!(third_message(hash, long), shake(&[&[3], hash, long]));
        let counter = [1, 2, 3, 4];
        assert_eq!(challenge(hash, &counter), shake(&[&[4], hash, &counter]));
    }

    #[test]
    fn digest_of_nothing_is_the_known_answer() {
        // NIST's example of SHAKE128 on the empty message.
        let first = 0x7f9c2ba4e88f827d616045507605853e_u128.to_be_bytes();
        let second = 0xd73b8093f6efbc88eb1a6eacfa66ef26_u128.to_be_bytes();
        for i in 0..8 {
            assert_eq!(lane(&digest(&[]), i), [first, second].concat());
        }
    }

    /// A stream's block has 21 words.
    #[test]
    fn digest_is_eight_streams_of_shake128() {
        for stripes in [1, 20, 21, 22, 41, 42, 43, 100] {
            let input = random(64 * stripes);
            for i in 0..8 {
                let mut stream = Xof::shake128().with(&lane(&input, i)).finish();
                assert_eq!(lane(&digest(&input), i), stream.read::<32>());
            }
        }
    }

    #[test]
    fn ciphers_match_fips_197_appendix_c() {
        let plain = block(0x00112233445566778899aabbccddeeff);
        let short = aes128(block(0x000102030405060708090a0b0c0d0e0f));
        let expected = block(0x69c4e0d86a7b0430d8cdb78070b4c55a).bits();
        let mut blocks = [plain; 11];
        encrypt128_all(&short, &mut blocks);
        assert_eq!(blocks.map(Block::bits), [expected; 11]);
        assert_eq!(encrypt128(&short, plain).bits(), expected);

        let long = aes256(&std::array::from_fn(|i| i as u8));
        let expected = block(0x8ea2b7ca516745bfeafc49904b496089).bits();
        assert_eq!(encrypt256(&long, plain).bits(), expected);
        assert_eq!(keystream(&long, plain.bits(), 1)[0].bits(), expected);
        assert_eq!(encrypt256_counters(&long, plain.bits())[0].bits(), expected);
    }

    /// The portable ciphers are run on one block at a time.
    #[test]
    fn bulk_calls_match_the_portable_ciphers() {
        let bytes = random(16 * 43);
        let word = |i: usize| Block::load(&bytes, 16 * i, 16);
        let (short, long) = (aes128(word(0)), aes256(bytes[..32].try_into().unwrap()));
        let portable_short = aes::aes128(word(0).bits());
        let portable_long = aes::aes256(word(0).bits(), word(1).bits());
        let first = word(2).bits();
        let counter = |i: usize| portable_long.encrypt(first ^ i as u128);
        for len in 0..=40 {
            let mut blocks: Vec<_> = (0..len).map(|i| word(3 + i)).collect();
            encrypt128_all(&short, &mut blocks);
            let stream = keystream(&long, first, len);
            assert_eq!(stream.len(), len);
            for i in 0..len {
                let expected = portable_short.encrypt(word(3 + i).bits());
                assert_eq!((blocks[i].bits(), stream[i].bits()), (expected, counter(i)));
            }
        }
        let eight = encrypt256_counters(&long, first).map(Block::bits);
        assert_eq!(eight, std::array::from_fn(counter));
    }
}
