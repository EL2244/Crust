//! From leaves to tags (`proofs.md`, §1, "Tags").
//!
//! Each leaf expands to a commitment and a [`Share`]. For each bit `t` of a tree's index there is a
//! *row*, the sum of the shares whose index has bit `t` set. The verifier adds the corrected total
//! of the tree wherever the hidden index has that bit set. This cancels the hidden leaf, and leaves
//! the prover's row plus `Δ_t` times what was committed.

use super::MASKS;
use super::crt;
use super::params::{Challenge, Params, TreeShape};
use super::proof::Proof;
use super::salt::Salt;
use super::tree;
use crate::ascon::WitnessBits;
use crate::oracle::{self, Aes128};
use crate::primitives::bits::{bit, store, transpose, truncate, window};
use crate::primitives::block::Block;
use crate::primitives::field::Gf128;

/// Leaves are expanded, and their commitments hashed, in batches of this size. It is part of the
/// proof format.
const BATCH: usize = 64;
const BATCH_BITS: usize = 6;
type Batch = [Block; BATCH];

/// The most blocks that a leaf expands to.
const MAX_BLOCKS: usize = 9;

/// A hash of the commitments to all leaves.
pub type Digest = [u8; 256];

/// What a leaf, or a sum of leaves, contributes to the committed values.
#[derive(Clone, Copy)]
pub struct Share {
    pub witness: WitnessBits,
    /// For each mask, a residue modulo the tree's polynomial.
    pub masks: [u32; MASKS],
}

impl Share {
    fn add(&mut self, other: &Self) {
        self.witness.add(&other.witness);
        for m in 0..MASKS {
            self.masks[m] ^= other.masks[m];
        }
    }
}

/// One party's view of the expanded trees.
pub struct Vole {
    pub digest: Digest,
    /// One row for each bit of the challenge.
    pub rows: Vec<Share>,
}

impl Vole {
    /// The prover's view, and the total of each tree.
    pub fn commit(params: Params, salt: &Salt, tops: &[[Block; 2]]) -> (Self, Vec<Share>) {
        let mut commitments = room_for_commitments(params);
        let (mut rows, mut totals) = (Vec::new(), Vec::new());
        for index in 0..params.tree_count() {
            let shape = params.tree(index);
            let leaves = tree::grow(salt, shape, &tops[index]);
            let hash = LeafHash::new(params, salt, shape);
            let sums = hash.sum(&leaves, None, &mut commitments);
            for t in 0..shape.depth {
                rows.push(hash.row(&sums, t));
            }
            totals.push(hash.total(&sums));
        }
        let digest = oracle::digest(&commitments);
        (Self { digest, rows }, totals)
    }

    /// Appends the opened seeds and the commitments of the hidden leaves.
    pub fn open(
        params: Params,
        salt: &Salt,
        tops: &[[Block; 2]],
        challenge: Challenge,
        bytes: &mut Vec<u8>,
    ) {
        let (mut siblings, mut commitments) = (Vec::new(), Vec::new());
        for index in 0..params.tree_count() {
            let shape = params.tree(index);
            let hidden = challenge.hidden_leaf(shape);
            let leaf = tree::open(salt, shape, &tops[index], hidden, &mut siblings);
            LeafHash::new(params, salt, shape).store_commitment(leaf, hidden, &mut commitments);
        }
        for i in 0..siblings.len() {
            store(bytes, siblings[i].bits(), Block::BYTES);
        }
        bytes.extend_from_slice(&commitments);
    }

    /// The verifier's view.
    pub fn reconstruct(salt: &Salt, proof: &Proof, challenge: Challenge) -> Self {
        let params = proof.params;
        let mut commitments = room_for_commitments(params);
        let mut rows = Vec::new();
        for index in 0..params.tree_count() {
            let shape = params.tree(index);
            let hidden = challenge.hidden_leaf(shape);
            let mut siblings = Vec::new();
            for t in 0..shape.depth {
                siblings.push(proof.seed(shape.first_bit + t));
            }
            let leaves = tree::regrow(salt, shape, &siblings, hidden);
            let hash = LeafHash::new(params, salt, shape);
            let stand_in = Some((hidden, proof.commitment(index)));
            let sums = hash.sum(&leaves, stand_in, &mut commitments);

            let mut total = hash.total(&sums);
            total.witness.add(&proof.correction(index));
            for t in 0..shape.depth {
                let mut row = hash.row(&sums, t);
                if bit(hidden as u128, t) {
                    row.add(&total);
                }
                rows.push(row);
            }
        }
        let digest = oracle::digest(&commitments);
        Self { digest, rows }
    }

    /// Lifts each column of the rows to K, which gives the prover's intercepts or the verifier's
    /// tags. The lift is linear, so it acts on whole rows before they are transposed.
    pub fn witness_tags(&self, params: Params) -> Vec<Gf128> {
        let lifts = crt::lifts(params);
        let mut planes = [WitnessBits::ZERO; 128];
        for r in 0..lifts.len() {
            add_to_planes(&mut planes, &self.rows[r].witness, lifts[r]);
        }
        let mut tags = Vec::with_capacity(128 * WitnessBits::WORDS);
        for word in 0..WitnessBits::WORDS {
            let mut square = [0; 128];
            for power in 0..128 {
                square[power] = planes[power].0[word];
            }
            transpose(&mut square);
            for column in 0..128 {
                tags.push(Gf128::new(square[column]));
            }
        }
        tags.truncate(WitnessBits::LEN);
        tags
    }
}

/// Adds `row` to the planes that the public `powers` select. This takes variable time.
#[inline]
fn add_to_planes(planes: &mut [WitnessBits; 128], row: &WitnessBits, mut powers: u128) {
    while powers != 0 {
        planes[powers.trailing_zeros() as usize].add(row);
        powers &= powers - 1;
    }
}

fn room_for_commitments(params: Params) -> Vec<u8> {
    let most_leaves = params.tree_count() << params.tree(0).depth;
    Vec::with_capacity(most_leaves * params.commitment_bytes())
}

/// The expansion of one tree's leaves.
///
/// Leaf `s` with index `j` gives the blocks `E_0(s + j) + E_n(s + j)` for `n = 1, 2, …`. They are
/// cut into the commitment, the tail of the witness share, and the shares of the masks. The head
/// of the witness share is the leaf itself.
struct LeafHash {
    commitment_bytes: usize,
    depth: usize,
    /// `E_0, E_1, …`
    ciphers: Vec<Aes128>,
}

impl LeafHash {
    fn new(params: Params, salt: &Salt, shape: TreeShape) -> Self {
        let (commitment_bytes, depth) = (params.commitment_bytes(), shape.depth);
        let bits = 8 * (commitment_bytes + WitnessBits::TAIL_BYTES) + MASKS * depth;
        let mut ciphers = Vec::new();
        for n in 0..1 + bits.div_ceil(128) {
            ciphers.push(salt.leaf_cipher(shape, n));
        }
        Self {
            commitment_bytes,
            depth,
            ciphers,
        }
    }

    fn store_commitment(&self, leaf: Block, index: usize, bytes: &mut Vec<u8>) {
        let input = leaf ^ Block::new(index as u128);
        let pad = oracle::encrypt128(&self.ciphers[0], input);
        let first = oracle::encrypt128(&self.ciphers[1], input) ^ pad;
        let second = oracle::encrypt128(&self.ciphers[2], input) ^ pad;
        store(bytes, first.bits(), Block::BYTES);
        store(bytes, second.bits(), self.commitment_bytes - Block::BYTES);
    }

    /// Sums the leaves and each block of their outputs, and appends their commitments. The
    /// verifier passes the index and the commitment of the leaf that it lacks.
    fn sum(
        &self,
        leaves: &[Block],
        stand_in: Option<(usize, [Block; 2])>,
        commitments: &mut Vec<u8>,
    ) -> Vec<IndexedSums> {
        let mut columns = vec![[Block::ZERO; BATCH]; self.ciphers.len()];
        let mut sums = Vec::new();
        for _ in 0..columns.len() {
            sums.push(IndexedSums::new());
        }
        for number in 0..leaves.len() / BATCH {
            self.expand(leaves, BATCH * number, &mut columns);
            if let Some((hidden, commitment)) = stand_in {
                if hidden / BATCH == number {
                    columns[1][hidden % BATCH] = commitment[0];
                    columns[2][hidden % BATCH] = commitment[1];
                }
            }
            self.store_commitments(&columns, commitments);
            for n in 0..columns.len() {
                sums[n].push(&columns[n]);
            }
        }
        sums
    }

    /// Expands the batch of leaves from index `first`. Column 0 gets the leaves, and column `n` gets
    /// block `n` of each output.
    fn expand(&self, leaves: &[Block], first: usize, columns: &mut [Batch]) {
        let mut inputs = [Block::ZERO; BATCH];
        columns[0].copy_from_slice(&leaves[first..first + BATCH]);
        for i in 0..BATCH {
            inputs[i] = leaves[first + i] ^ Block::new((first + i) as u128);
        }
        let mut pads = inputs;
        oracle::encrypt128_all(&self.ciphers[0], &mut pads);
        for n in 1..columns.len() {
            encrypt_and_add(&self.ciphers[n], &inputs, &pads, &mut columns[n]);
        }
    }

    /// Appends the first block of each commitment in a batch, then byte 16 of each, and so on.
    fn store_commitments(&self, columns: &[Batch], bytes: &mut Vec<u8>) {
        let mut firsts = [0; 16 * BATCH];
        for i in 0..BATCH {
            firsts[16 * i..16 * i + 16].copy_from_slice(&columns[1][i].to_bytes());
        }
        bytes.extend_from_slice(&firsts);
        for byte in 0..self.commitment_bytes - Block::BYTES {
            let mut stripe = [0; BATCH];
            for i in 0..BATCH {
                stripe[i] = (columns[2][i].bits() >> (8 * byte)) as u8;
            }
            bytes.extend_from_slice(&stripe);
        }
    }

    /// The sum of the shares whose index has bit `t` set.
    fn row(&self, sums: &[IndexedSums], t: usize) -> Share {
        let mut words = [0; MAX_BLOCKS + 2];
        for n in 0..sums.len() {
            words[n] = sums[n].with_index_bit(t).bits();
        }
        self.parse(&words)
    }

    fn total(&self, sums: &[IndexedSums]) -> Share {
        let mut words = [0; MAX_BLOCKS + 2];
        for n in 0..sums.len() {
            words[n] = sums[n].total().bits();
        }
        self.parse(&words)
    }

    /// Reads a share from a leaf followed by its output. This is linear, so it is done after summing.
    fn parse(&self, words: &[u128; MAX_BLOCKS + 2]) -> Share {
        let tail = 128 + 8 * self.commitment_bytes;
        let mut witness = [words[0]; WitnessBits::WORDS];
        for i in 1..WitnessBits::WORDS {
            witness[i] = window(words, tail + 128 * (i - 1));
        }
        let last = WitnessBits::WORDS - 1;
        witness[last] = truncate(witness[last], WitnessBits::LEN % 128);
        let mut masks = [0; MASKS];
        for m in 0..MASKS {
            let start = tail + 8 * WitnessBits::TAIL_BYTES + m * self.depth;
            masks[m] = truncate(window(words, start), self.depth) as u32;
        }
        Share {
            witness: WitnessBits(witness),
            masks,
        }
    }
}

/// Works on eight blocks at a time, which stay in registers.
#[inline]
fn encrypt_and_add(cipher: &Aes128, inputs: &Batch, pads: &Batch, outputs: &mut Batch) {
    for group in 0..BATCH / 8 {
        let first = 8 * group;
        let mut blocks = [Block::ZERO; 8];
        blocks.copy_from_slice(&inputs[first..first + 8]);
        oracle::encrypt128_all(cipher, &mut blocks);
        for i in 0..8 {
            outputs[first + i] = blocks[i] ^ pads[first + i];
        }
    }
}

/// Sums of a long list of blocks by the bits of their indices, at two additions for each block.
///
/// The low bits of an index are its position in a batch, and the high bits number the batch.
struct IndexedSums {
    by_position: Batch,
    by_batch: Vec<Block>,
}

impl IndexedSums {
    fn new() -> Self {
        Self {
            by_position: [Block::ZERO; BATCH],
            by_batch: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, batch: &Batch) {
        let mut all = Block::ZERO;
        for i in 0..BATCH {
            self.by_position[i] ^= batch[i];
            all ^= batch[i];
        }
        self.by_batch.push(all);
    }

    fn total(&self) -> Block {
        let mut sum = Block::ZERO;
        for i in 0..BATCH {
            sum ^= self.by_position[i];
        }
        sum
    }

    /// The sum of the blocks whose index has bit `t` set.
    fn with_index_bit(&self, t: usize) -> Block {
        if t < BATCH_BITS {
            sum_with_index_bit(&self.by_position, t)
        } else {
            sum_with_index_bit(&self.by_batch, t - BATCH_BITS)
        }
    }
}

fn sum_with_index_bit(blocks: &[Block], t: usize) -> Block {
    let mut sum = Block::ZERO;
    for i in 0..blocks.len() {
        if (i >> t) & 1 == 1 {
            sum ^= blocks[i];
        }
    }
    sum
}
