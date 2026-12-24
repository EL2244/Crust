//! The hashes and generators that stand for the design's random oracles, one
//! function for each use.
//!
//! The encodings are those that `c/crosscheck.py` specifies.

use vrf_primitives::keccak::Xof;
use vrf_primitives::keccak8::{Stream8, Xof8};

use crate::backend::{self, BATCH, Block, Keccak};
use crate::circuit::{CONSTRAINTS, WitnessBits};
use crate::params::*;
use crate::primitives::bits::Bits;
use crate::primitives::field::Gf128;
use crate::proof::FIRST_MESSAGE_BYTES;
use crate::voleith::MATRIX_LEN;
use crate::voleith::tree::{Leaf, TAPE_WORDS};
use crate::{PublicKey, Statement};

// The first byte of each hash input.
const STATEMENT: u8 = 0;
const FIRST_MESSAGE: u8 = 1;
const SECOND_MESSAGE: u8 = 2;
const THIRD_MESSAGE: u8 = 3;
const GRINDING: u8 = 4;
const KEY: u8 = 5;
const INPUT: u8 = 6;
const OUTPUT: u8 = 7;
const RING: u8 = 8;
const NODE: u8 = 9;
const COMMITMENTS: u8 = 10;
const LABEL: u8 = 11;
const LINE_MATRIX: u8 = 12;
const CONSTRAINT_WEIGHTS: u8 = 13;

/// H("key"), the point at which F gives the public key.
pub fn key_point() -> Lanes {
    finish(start(KEY))
}

/// H("input", x), the point at which F gives the value v.
pub fn input_point(input: &[u8]) -> Lanes {
    finish(start(INPUT).with(input))
}

/// H′(x, v). The value goes first because its length is fixed.
pub fn output(input: &[u8], value: &Lanes) -> [u8; 32] {
    let mut hash = start(OUTPUT);
    absorb_words(&mut hash, value);
    hash.with(input).finish().read()
}

/// The hash of a ring.
pub fn ring(keys: &[PublicKey]) -> Digest {
    let mut bytes = Vec::new();
    for i in 0..keys.len() {
        for j in 0..5 {
            bytes.extend_from_slice(&keys[i].0[j].to_le_bytes());
        }
    }
    finish(start(RING).with(&bytes))
}

/// h0, which also salts the tree and the labels. The ring enters by its hash.
pub fn statement(statement: &Statement<'_>, value: &Lanes, salt: Block) -> Digest {
    let mut hash = start_statement(statement.suite);
    absorb_words(&mut hash, &statement.ring.hash);
    absorb_words(&mut hash, value);
    hash.absorb(&salt.to_le_bytes());
    hash.absorb(&(statement.input.len() as u64).to_le_bytes());
    finish(hash.with(statement.input).with(statement.message))
}

/// The children of the nodes at a batch of positions.
pub fn nodes(
    suite: Suite,
    h0: &Digest,
    positions: &[u64; BATCH],
    seeds: &[Block; BATCH],
) -> [[Block; 2]; BATCH] {
    expand_seeds(suite, h0, positions, seeds)
}

/// The expansions of the leaves at a batch of positions.
pub fn leaves(
    suite: Suite,
    h0: &Digest,
    positions: &[u64; BATCH],
    seeds: &[Block; BATCH],
) -> [Leaf; BATCH] {
    let blocks = expand_seeds::<{ 2 + TAPE_WORDS / 2 }>(suite, h0, positions, seeds);
    let mut leaves = [Leaf {
        commitment: [0; 4],
        tape: Bits([0; TAPE_WORDS]),
    }; BATCH];
    for i in 0..BATCH {
        leaves[i] = Leaf {
            commitment: words(&blocks[i], 0),
            tape: Bits(words(&blocks[i], 2)),
        };
    }
    leaves
}

/// The hashes of the labels, each cut to one bit for each mask.
pub fn labels(h0: &Digest, labels: &[WitnessBits]) -> [u64; PRODUCTS] {
    let mut hashes = [0; PRODUCTS];
    for batch in 0..PRODUCTS / BATCH {
        let words = label_batch(h0, labels, BATCH * batch);
        for i in 0..BATCH {
            hashes[BATCH * batch + i] = words[i] % (1 << MASKS);
        }
    }
    hashes
}

/// h1. The words of the commitments are dealt in turn to eight hashes, whose digests stand for them.
pub fn first_message(
    h0: &Digest,
    commitments: &[Digest],
    message: &[u8; FIRST_MESSAGE_BYTES],
) -> Digest {
    let mut batch = start_batch(COMMITMENTS, &consecutive(0), h0);
    for i in 0..commitments.len() / 2 {
        let (a, b) = (&commitments[2 * i], &commitments[2 * i + 1]);
        batch.absorb::<Keccak>(&[a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]);
    }
    let mut digests = batch.finish();
    let mut hash = start(FIRST_MESSAGE);
    absorb_words(&mut hash, h0);
    for _ in 0..4_usize {
        absorb_words(&mut hash, &digests.squeeze::<Keccak>());
    }
    finish(hash.with(message))
}

/// The matrix R, by rows.
pub fn line_matrix(suite: Suite, h1: &Digest) -> Vec<Gf128> {
    expand_challenge(suite, LINE_MATRIX, h1, MATRIX_LEN)
}

/// h2.
pub fn second_message(
    h1: &Digest,
    alpha: &[Gf128; LINE_CHECKS],
    beta: &[Gf128; LINE_CHECKS],
) -> Digest {
    hash_message(SECOND_MESSAGE, h1, alpha, beta)
}

/// The challenge χ.
pub fn constraint_weights(suite: Suite, h2: &Digest) -> Vec<Gf128> {
    expand_challenge(suite, CONSTRAINT_WEIGHTS, h2, CONSTRAINTS)
}

/// h3.
pub fn third_message(h2: &Digest, polynomial: &[Gf128; DEGREE - 1], constant: Gf128) -> Digest {
    hash_message(THIRD_MESSAGE, h2, polynomial, &[constant])
}

/// For a batch of counters from `first` on, the bits of a challenge and the word that shows work.
pub fn grinding(h3: &Digest, first: u64) -> ([u128; BATCH], [u64; BATCH]) {
    let mut output = start_batch(GRINDING, &consecutive(first), h3).finish();
    let bits = squeeze_blocks(&mut output);
    (bits, output.squeeze::<Keccak>())
}

/// Starts one hash.
fn start(domain: u8) -> Xof {
    Xof::shake128().with(&[domain])
}

/// Starts h0 with the parameters.
fn start_statement(suite: Suite) -> Xof {
    let masked_wires = 0;
    let parameters = [
        RING_SIZE as u32,
        masked_wires,
        suite as u32,
        DEGREE as u32,
        GROUPS as u32,
        CHALLENGE_BITS as u32,
        GRINDING_BITS,
        MAX_OPENED_SEEDS as u32,
    ];
    let mut hash = start(STATEMENT);
    for i in 0..parameters.len() {
        hash.absorb(&parameters[i].to_le_bytes());
    }
    hash
}

/// Appends little-endian words to the message.
fn absorb_words(hash: &mut Xof, words: &[u64]) {
    for i in 0..words.len() {
        hash.absorb(&words[i].to_le_bytes());
    }
}

/// The first `N` little-endian words of the output.
fn finish<const N: usize>(hash: Xof) -> [u64; N] {
    let mut output = hash.finish();
    let mut words = [0; N];
    for i in 0..N {
        words[i] = u64::from_le_bytes(output.read());
    }
    words
}

/// h2 or h3, which covers the elements that are sent and those that the verifier solves for.
fn hash_message(domain: u8, previous: &Digest, sent: &[Gf128], implied: &[Gf128]) -> Digest {
    let mut hash = start(domain);
    absorb_words(&mut hash, previous);
    for i in 0..sent.len() {
        hash.absorb(&sent[i].0.to_le_bytes());
    }
    for i in 0..implied.len() {
        hash.absorb(&implied[i].0.to_le_bytes());
    }
    finish(hash)
}

/// Starts a batch of hashes, each on its own seven-byte index and then `digest`.
fn start_batch(domain: u8, indices: &[u64; BATCH], digest: &Digest) -> Xof8 {
    let mut first = [0; BATCH];
    for i in 0..BATCH {
        first[i] = (indices[i] << 8) | domain as u64;
    }
    let mut batch = Xof8::shake128();
    batch.absorb::<Keccak>(&first);
    for i in 0..4 {
        batch.absorb::<Keccak>(&[digest[i]; BATCH]);
    }
    batch
}

/// A batch of indices that count up from `first`.
fn consecutive(first: u64) -> [u64; BATCH] {
    let mut indices = [0; BATCH];
    for i in 0..BATCH {
        indices[i] = first + i as u64;
    }
    indices
}

/// The next block of each output.
fn squeeze_blocks(output: &mut Stream8) -> [Block; BATCH] {
    let low = output.squeeze::<Keccak>();
    let high = output.squeeze::<Keccak>();
    let mut blocks = [0; BATCH];
    for i in 0..BATCH {
        blocks[i] = low[i] as Block | (high[i] as Block) << 64;
    }
    blocks
}

/// The first `N` words of the blocks from `first` on.
fn words<const N: usize>(blocks: &[Block], first: usize) -> [u64; N] {
    let mut words = [0; N];
    for i in 0..N / 2 {
        words[2 * i] = blocks[first + i] as u64;
        words[2 * i + 1] = (blocks[first + i] >> 64) as u64;
    }
    words
}

/// The first words of the hashes of a batch of labels, from `first` on.
fn label_batch(h0: &Digest, labels: &[WitnessBits], first: usize) -> [u64; BATCH] {
    let mut batch = start_batch(LABEL, &consecutive(first as u64), h0);
    for word in 0..WITNESS_WORDS {
        let mut words = [0; BATCH];
        for i in 0..BATCH {
            words[i] = labels[first + i].0[word];
        }
        batch.absorb::<Keccak>(&words);
    }
    batch.finish().squeeze::<Keccak>()
}

/// Expands the seeds at some positions of the tree into `N` blocks each.
fn expand_seeds<const N: usize>(
    suite: Suite,
    h0: &Digest,
    positions: &[u64; BATCH],
    seeds: &[Block; BATCH],
) -> [[Block; N]; BATCH] {
    match suite {
        Suite::Aes => {
            let mut nonces = [0; BATCH];
            for i in 0..BATCH {
                nonces[i] = h0[0] as Block | ((h0[1] ^ positions[i]) as Block) << 64;
            }
            backend::aes128_ctr(seeds, &nonces)
        }
        Suite::Shake => hash_seeds(h0, positions, seeds),
    }
}

fn hash_seeds<const N: usize>(
    h0: &Digest,
    positions: &[u64; BATCH],
    seeds: &[Block; BATCH],
) -> [[Block; N]; BATCH] {
    let (mut low, mut high) = ([0; BATCH], [0; BATCH]);
    for i in 0..BATCH {
        low[i] = seeds[i] as u64;
        high[i] = (seeds[i] >> 64) as u64;
    }
    let mut batch = start_batch(NODE, positions, h0);
    batch.absorb::<Keccak>(&low);
    batch.absorb::<Keccak>(&high);
    let mut output = batch.finish();
    let mut expansions = [[0; N]; BATCH];
    for block in 0..N {
        let blocks = squeeze_blocks(&mut output);
        for i in 0..BATCH {
            expansions[i][block] = blocks[i];
        }
    }
    expansions
}

/// Expands a digest into `len` public elements of K, where `len` is a multiple of four.
fn expand_challenge(suite: Suite, domain: u8, digest: &Digest, len: usize) -> Vec<Gf128> {
    let mut blocks = vec![0; len];
    match suite {
        Suite::Aes => {
            let key = [
                digest[0] as Block | (digest[1] as Block) << 64,
                digest[2] as Block | (digest[3] as Block) << 64,
            ];
            backend::aes256_ctr(&key, (domain as Block) << 56, &mut blocks);
        }
        Suite::Shake => hash_challenge(domain, digest, &mut blocks),
    }
    let mut elements = Vec::with_capacity(len);
    for i in 0..len {
        elements.push(Gf128(blocks[i]));
    }
    elements
}

/// The words of the blocks come in turn from eight hashes.
fn hash_challenge(domain: u8, digest: &Digest, blocks: &mut [Block]) {
    let mut output = start_batch(domain, &consecutive(0), digest).finish();
    for i in 0..blocks.len() / 4 {
        let words = output.squeeze::<Keccak>();
        for j in 0..4 {
            blocks[4 * i + j] = words[2 * j] as Block | (words[2 * j + 1] as Block) << 64;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Ring;

    #[test]
    fn long_inputs_are_parted_from_the_message() {
        let ring = &Ring::new(&[PublicKey([0; 5]); RING_SIZE]).unwrap();
        let bytes = vec![0; 1 << 17];
        let digest = |len: usize| {
            let (input, message) = bytes.split_at(len);
            let parted = Statement {
                suite: Suite::Aes,
                ring,
                input,
                message,
            };
            statement(&parted, &[0; 5], 0)
        };
        for bit in 0..17 {
            assert_ne!(digest(0), digest(1 << bit));
        }
    }
}
