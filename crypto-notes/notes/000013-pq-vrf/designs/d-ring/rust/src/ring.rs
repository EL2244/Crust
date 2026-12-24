//! The ring, the selector and the table polynomial of the design's section 3.
//!
//! A member's index is written in mixed radix, and the selector s has a one-hot
//! vector for each digit. The table polynomial then gives that member's key:
//!
//! ```text
//! T(s) = Σ pk[i_1, …, i_t] · s_1[i_1] ⋯ s_t[i_t].
//! ```

use crate::oracle;
use crate::params::{DEGREE, Digest, RING_SIZE, SELECTOR_LENGTHS};
use crate::primitives::field::{Gf128, dot};
use crate::primitives::secret::{self, SecretBuffer};
use crate::{Error, PublicKey};

/// The number of elements of K into which a public key is packed.
pub const PACKED_KEY_LEN: usize = 3;

/// The number of places in the table, which is the product of the selector's lengths.
const PLACES: usize = 1152;

/// An ordered list of [`RING_SIZE`] public keys, with its hash.
#[derive(Clone, Debug)]
pub struct Ring {
    keys: Vec<PublicKey>,
    pub(crate) hash: Digest,
}

impl Ring {
    /// Copies and hashes the keys, which need not be distinct.
    ///
    /// # Errors
    ///
    /// Fails unless there are exactly [`RING_SIZE`] of them.
    pub fn new(keys: &[PublicKey]) -> Result<Self, Error> {
        if keys.len() != RING_SIZE {
            return Err(Error::RingSize(keys.len()));
        }
        Ok(Self {
            keys: keys.to_vec(),
            hash: oracle::ring(keys),
        })
    }

    /// The keys, in order.
    pub fn keys(&self) -> &[PublicKey] {
        &self.keys
    }

    /// The selector of the last place that holds `key`. The place is secret, so
    /// every key is read, and only membership is revealed.
    pub(crate) fn selector_for(&self, key: &PublicKey) -> Result<u64, Error> {
        let (mut selector, mut found) = (0, 0);
        for index in 0..self.keys.len() {
            let same = secret::equal_mask(&self.keys[index].0, &key.0);
            selector ^= (selector ^ selector_bits(index)) & same;
            found |= same;
        }
        if found == 0 {
            return Err(Error::NotInRing);
        }
        Ok(selector)
    }

    /// The coefficients of T, with each packed key compressed to one element by
    /// `weights`. Spare places repeat the last member.
    pub(crate) fn table(&self, weights: &[Gf128]) -> Vec<Gf128> {
        let mut table = Vec::with_capacity(PLACES);
        for place in 0..PLACES {
            let member = if place < RING_SIZE {
                place
            } else {
                RING_SIZE - 1
            };
            table.push(dot(&pack(&self.keys[member]), weights));
        }
        table
    }
}

/// A public key as elements of K.
fn pack(key: &PublicKey) -> [Gf128; PACKED_KEY_LEN] {
    let words = &key.0;
    [
        Gf128(words[0] as u128 | (words[1] as u128) << 64),
        Gf128(words[2] as u128 | (words[3] as u128) << 64),
        Gf128(words[4] as u128),
    ]
}

/// The committed bits of the selector for a public index.
pub fn selector_bits(mut index: usize) -> u64 {
    let (mut bits, mut offset) = (0, 0);
    for vector in 0..DEGREE {
        let length = SELECTOR_LENGTHS[vector];
        let committed = (1 << (length - 1)) - 1;
        bits |= ((1 << (index % length)) & committed) << offset;
        index /= length;
        offset += length - 1;
    }
    bits
}

/// The number of constraints on the selector.
pub const ONE_HOT_CONSTRAINTS: usize = 2;

/// Each committed entry times the sum of its predecessors, at a point over K. Only
/// the first two vectors have a second entry. On bits, these vanish exactly when
/// every vector is one-hot.
pub fn one_hot(selector: &[Gf128]) -> [Gf128; ONE_HOT_CONSTRAINTS] {
    [selector[1] * selector[0], selector[3] * selector[2]]
}

/// Evaluates T at the selector's committed entries, by folding its coefficients
/// with one vector at a time.
pub fn look_up(selector: &[Gf128], table: &[Gf128]) -> Gf128 {
    let mut level = SecretBuffer(table.to_vec());
    let (mut len, mut offset) = (table.len(), 0);
    for vector in 0..DEGREE {
        let radix = SELECTOR_LENGTHS[vector];
        len /= radix;
        fold(&selector[offset..offset + radix - 1], &mut level.0, len);
        offset += radix - 1;
    }
    level.0[0]
}

/// Makes the first `len` coefficients of the next level. The last entry of the
/// vector is not committed, and is one plus the sum of the others.
fn fold(vector: &[Gf128], level: &mut [Gf128], len: usize) {
    let mut last = Gf128::ONE;
    for i in 0..vector.len() {
        last += vector[i];
    }
    let radix = vector.len() + 1;
    for i in 0..len {
        let end = radix * i + radix - 1;
        level[i] = dot(vector, &level[radix * i..end]) + last * level[end];
    }
}
