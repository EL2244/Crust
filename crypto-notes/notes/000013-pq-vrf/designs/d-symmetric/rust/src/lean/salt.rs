//! The salt, and the cipher keys that it fixes for one proof (`proofs.md`, §6, "AES trees").

use super::params::{Params, TreeShape};
use crate::ascon::{DEGREE, Statement, WitnessBits};
use crate::oracle::{self, Aes128, Aes256};
use crate::primitives::bits::store;
use crate::primitives::block::Block;

/// The number by which `lean.c` names this relation.
const RELATION_ID: usize = (1 << 1) | (DEGREE << 3) | (WitnessBits::LEN << 10);

/// A hash of the relation, the parameters and the statement, which is not sent.
///
/// **Two different proofs under one salt reveal the key.** They open the same trees at different
/// leaves, and the leaves of a tree sum to the key's first 128 bits. So a proof must depend only on
/// the salt and the witness.
pub struct Salt {
    pub bytes: [u8; 32],
    /// Soundness needs distinct cipher keys, so they are this permutation at distinct points.
    keys: Aes256,
}

impl Salt {
    pub fn new(params: Params, statement: &Statement) -> Self {
        let header = header(params);
        let key = &statement.commitment.0;
        let bytes = oracle::salt(&header, key, statement.input, &statement.value);
        Self {
            bytes,
            keys: oracle::aes256(&bytes),
        }
    }

    /// The cipher that splits the nodes at one level of a tree.
    pub fn node_cipher(&self, tree: TreeShape, level: usize) -> Aes128 {
        self.tree_cipher(0, tree, level)
    }

    /// The cipher `E_n` of a tree's leaves.
    pub fn leaf_cipher(&self, tree: TreeShape, n: usize) -> Aes128 {
        self.tree_cipher(1, tree, n)
    }

    /// A pair of cipher keys for each of `count` labels.
    pub fn label_keys(&self, count: usize) -> Vec<Block> {
        oracle::keystream(&self.keys, 1 << 63, 2 * count)
    }

    fn tree_cipher(&self, kind: u128, tree: TreeShape, position: usize) -> Aes128 {
        let point = (kind << 64) | ((tree.index as u128) << 32) | position as u128;
        oracle::aes128(oracle::encrypt256(&self.keys, Block::new(point)))
    }
}

/// The relation and the parameters, as 24 words of four bytes.
fn header(params: Params) -> Vec<u8> {
    let mut header = Vec::with_capacity(4 * (4 + Params::MAX_TREES));
    store(&mut header, RELATION_ID as u128, 4);
    store(&mut header, params.tree_count() as u128, 4);
    store(&mut header, params.challenge_bits() as u128, 4);
    store(&mut header, params.commitment_bytes() as u128, 4);
    for index in 0..params.tree_count() {
        store(&mut header, params.tree(index).depth as u128, 4);
    }
    for _ in params.tree_count()..Params::MAX_TREES {
        store(&mut header, 0, 4);
    }
    header
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascon::KeyCommitment;

    #[test]
    fn the_salt_reads_the_last_byte_of_a_long_input() {
        let salt = |last| {
            let input = &[&[0; 100_000][..], &[last]].concat();
            let (commitment, value) = (KeyCommitment([1; 56]), [2; 40]);
            let statement = Statement {
                commitment,
                input,
                value,
            };
            Salt::new(Params::Fast, &statement).bytes
        };
        assert_ne!(salt(0), salt(1));
    }
}
