//! Gen, Enc, Encaps and Decaps, with their byte encodings.
//!
//! A matrix with 64 columns is an array of words, one for each row, and column r is bit r.

use crate::code::{InnerCode, Message};
use crate::oblivious::{fetch, opaque, select};
use crate::params::{Params, ROW_WORDS};
use crate::secret::Secret;
use crate::shake::*;
use std::array::from_fn;
use std::hint::black_box;
use std::simd::prelude::*;

// The constants that separate the uses of SHAKE256.
const DOMAIN_A: u64x8 = u64x8::splat(0);
const DOMAIN_S: u64x8 = u64x8::splat(3);
const DOMAIN_SETS: u64x8 = u64x8::splat(10);

/// A public key is label || seed_A, followed by the sums.
const PK_HEADER: usize = 8 + 32;
/// A ciphertext is salt || tau || r0 || r1, followed by the compressed matrix.
pub const CT_HEADER: usize = 32 + 48 + 48 + 24;
const ROW_BYTES: usize = 8 * ROW_WORDS;

pub fn public_key_len(params: &Params) -> usize {
    PK_HEADER + ROW_BYTES * params.sets()
}

pub fn ciphertext_len(params: &Params) -> usize {
    CT_HEADER + params.tree.compressed_len
}

/// Eight rows of A, or eight sums, or eight columns of S: one in each lane.
type EightRows = [u64x8; ROW_WORDS];

/// A is never stored. Its rows are hashed when needed, so their indices may be secret.
fn rows_of_a(seed_a: &[u64], indices: u64x8) -> EightRows {
    shake256_x8(seed_a, &[DOMAIN_A, indices])
}

// ---- Gen

/// What a secret key expands to.
pub struct Recipient {
    /// Lane l of entry w i + t is the t-th row of the secret set 8 i + l.
    sets: Secret<u64x8>,
    pub pk: Vec<u8>,
    h: [u64; 4],
}

pub fn generate(params: &Params, sk: &[u64; 8]) -> Recipient {
    let sizes = [
        64 * ROW_WORDS,
        params.rows,
        params.weight,
        params.sets_per_block,
        params.tag_steps,
        params.tree.compressed_len,
    ];
    let input: [u64; 15] = concat(&[sk, &[params.label], &sizes.map(|size| size as u64)]);
    let seeds: [u64; 12] = shake256(&input);
    let (seed_x, seed_a) = seeds.split_at(8);

    let mut pk = vec![0; public_key_len(params)];
    write_bytes(&concat::<5>(&[&[params.label], seed_a]), &mut pk);

    let mut sets = Secret::zeros(params.sets() / 8 * params.weight);
    for (i, eight_sets) in sets.chunks_mut(params.weight).enumerate() {
        draw_sets(params.rows as u64, seed_x, 8 * i, eight_sets);
        let mut sums = [u64x8::splat(0); ROW_WORDS];
        for &indices in eight_sets.iter() {
            for (sum, row) in sums.iter_mut().zip(rows_of_a(seed_a, indices)) {
                *sum ^= row;
            }
        }
        for lane in 0..8 {
            let at = PK_HEADER + ROW_BYTES * (8 * i + lane);
            write_bytes(&sums.map(|word| word[lane]), &mut pk[at..]);
        }
    }
    Recipient { sets, h: digest(&pk), pk }
}

/// Draws the secret sets first, ..., first + 7 by rejection sampling, one in each lane.
///
/// It always reads two hash blocks. A set needs a third with probability below 2^-400.
fn draw_sets(rows: u64, seed_x: &[u64], first: usize, sets: &mut [u64x8]) {
    let n = u64x8::splat(rows);
    let multiples = u64x8::splat((1 << 32) / rows);
    let mut blocks = first_blocks(SHAKE256, seed_x, &[DOMAIN_SETS, eight_from(first)]);
    let mut found = u64x8::splat(0);
    sets.fill(u64x8::splat(u64::MAX));
    for block in 1.. {
        for i in 0..2 * SHAKE256 {
            let integer = (blocks[i / 2] >> (32 * (i as u64 % 2))) & u64x8::splat(0xffff_ffff);
            // Reduce modulo n without dividing. The estimated quotient is at most 1 too small.
            let nearly = integer - ((integer * multiples) >> 32) * n;
            let residue = nearly.simd_min(nearly - n);

            let in_range = integer.simd_lt(multiples * n);
            let accept = sets.iter().fold(in_range, |new, row| new & row.simd_ne(residue));
            for (t, row) in sets.iter_mut().enumerate() {
                let here = accept & found.simd_eq(u64x8::splat(t as u64));
                *row = select(opaque(here), residue, *row);
            }
            found += opaque(accept) & u64x8::splat(1);
        }
        if block >= 2 && found.simd_ge(u64x8::splat(sets.len() as u64)).all() {
            return;
        }
        permute(&mut blocks);
    }
}

// ---- The two expensive hash functions

/// The ends of eight chains. Lane l follows chain `chains[l]` of xi = h || salt || m, where m is
/// lane l of `messages`. Each step hashes xi, the numbers of the chain and the step, and the link,
/// which is the first 32 bytes of the block before.
fn chain_ends(h_salt: &[u64; 8], messages: &[u64x8; 3], chains: u64x8, steps: usize) -> State {
    let [m0, m1, m2] = *messages;
    let mut block = State::default();
    for step in 1..=steps as u64 {
        let position = (chains << 32) + u64x8::splat(step);
        let own = [m0, m1, m2, position, block[0], block[1], block[2], block[3]];
        block = first_blocks(SHAKE256, h_salt, &own);
    }
    block
}

/// Tag, for eight messages: the first 48 bytes of the end of chain 8.
fn tags(params: &Params, h_salt: &[u64; 8], messages: &[u64x8; 3]) -> [u64x8; 6] {
    let ends = chain_ends(h_salt, messages, u64x8::splat(8), params.tag_steps);
    from_fn(|i| ends[i])
}

/// Slow: the sum of the ends of chains 0 to 7. The message is the same in all lanes.
fn slow(params: &Params, h_salt: &[u64; 8], message: &[u64x8; 3]) -> [u64; SHAKE256] {
    let ends = chain_ends(h_salt, message, eight_from(0), params.slow_steps);
    from_fn(|i| ends[i].reduce_xor())
}

/// A message as it appears in xi: six integers of four bytes.
fn message_words(m: Message) -> [u64; 3] {
    from_fn(|i| m[2 * i] as u64 | (m[2 * i + 1] as u64) << 32)
}

// ---- Enc and Encaps

/// What step 1 of Enc derives from a salted message.
struct Hashed {
    /// salt || tau || r0 || r1
    header: [u64; CT_HEADER / 8],
    r0: [u64; 6],
    key: [u64; 4],
    rnd: [u64; 4],
}

fn hash_message(params: &Params, h_salt: &[u64; 8], m: Message) -> Hashed {
    let message = message_words(m).map(u64x8::splat);
    let tau = tags(params, h_salt, &message).map(|word| word[0]);
    let slow = slow(params, h_salt, &message);
    let (r0, key, rnd, r1) = (&slow[..6], &slow[6..10], &slow[10..14], &slow[14..]);
    Hashed {
        header: concat(&[&h_salt[4..], &tau, r0, r1]),
        r0: concat(&[r0]),
        key: concat(&[key]),
        rnd: concat(&[rnd]),
    }
}

/// Eight rows times S. The columns of S are stored one after the other.
fn times_s(rows: &EightRows, s: &[u64]) -> u64x8 {
    // Entry r of the product is the parity of words[r].
    let mut words: [u64x8; 64] = from_fn(|r| {
        let terms = rows.iter().zip(&s[ROW_WORDS * r..][..ROW_WORDS]);
        terms.fold(u64x8::splat(0), |sum, (&row, &column)| sum ^ (row & u64x8::splat(column)))
    });
    // Each round folds every word to half its width, and interleaves the words in pairs.
    for shift in [32u64, 16, 8, 4, 2, 1] {
        let lower = u64x8::splat(u64::MAX / ((1 << shift) + 1));
        for i in 0..shift as usize {
            let (x, y) = (words[i], words[i + shift as usize]);
            words[i] = select(lower, x ^ (x >> shift), y ^ (y << shift));
        }
    }
    words[0]
}

/// Steps 2 to 4 of Enc. Returns the ciphertext, and whether the compression aborted.
///
/// The string r0 and its inner code are arguments, so that Decaps can use the ones that it
/// received. If they are not those of the message, the headers differ in any case.
fn encrypt(
    params: &Params,
    pk: &[u8],
    m: Message,
    hashed: &Hashed,
    r0: &[u64; 6],
    inner_code: &InnerCode,
) -> (Secret<u8>, bool) {
    let sigma = &r0[..4];
    let sigma_rnd: [u64; 8] = concat(&[sigma, &hashed.rnd]);

    let mut s = Secret::zeros(64 * ROW_WORDS);
    for (i, eight_columns) in s.chunks_mut(8 * ROW_WORDS).enumerate() {
        let columns: EightRows = shake256_x8(&sigma_rnd, &[DOMAIN_S, eight_from(8 * i)]);
        for (lane, column) in eight_columns.chunks_mut(ROW_WORDS).enumerate() {
            column.copy_from_slice(&columns.map(|word| word[lane]));
        }
    }

    // Z = M S + C(m), where M is A with the sums below it.
    let mut z = Secret::zeros(params.rows + params.sets());
    let (top, bottom) = z.split_at_mut(params.rows);
    let seed_a: [u64; 4] = to_words(&pk[8..]);
    for (i, product) in top.chunks_mut(8).enumerate() {
        times_s(&rows_of_a(&seed_a, eight_from(8 * i)), &s).copy_to_slice(product);
    }
    for (product, sums) in bottom.chunks_mut(8).zip(pk[PK_HEADER..].chunks(8 * ROW_BYTES)) {
        let word = |i| u64x8::from_array(from_fn(|lane| word_at(sums, ROW_BYTES * lane + 8 * i)));
        times_s(&from_fn(word), &s).copy_to_slice(product);
    }
    inner_code.add_codeword(m, bottom);

    let mut ct = Secret::zeros(ciphertext_len(params));
    write_bytes(&hashed.header, &mut ct);
    let aborted = params.tree.compress(sigma, &sigma_rnd, &mut z, &mut ct[CT_HEADER..]);
    (ct, aborted)
}

/// Encaps, on 64 fresh random bytes.
pub fn encapsulate(params: &Params, pk: &[u8], fresh: &[u64; 8]) -> Option<(Vec<u8>, [u64; 4])> {
    if pk.len() != public_key_len(params) || word_at(pk, 0) != params.label {
        return None;
    }
    let h = digest(pk);
    let drawn: [u64; 7] = shake256(&concat::<13>(&[&h, fresh, &[0]]));
    let (salt, integers) = drawn.split_at(4);
    let m = params.code.message(from_fn(|i| (integers[i / 2] >> (32 * (i % 2))) as u32));

    let hashed = hash_message(params, &concat(&[&h, salt]), m);
    let inner_code = InnerCode::derive(&params.code, params.sets_per_block, &hashed.r0);
    let (ct, aborted) = encrypt(params, pk, m, &hashed, &hashed.r0, &inner_code);
    (!aborted).then(|| (ct.to_vec(), hashed.key))
}

// ---- Decaps

/// Expands Y, and adds the rows of each secret set to the row of its sum. This cancels S.
fn noisy_codeword(params: &Params, sets: &[u64x8], sigma: &[u64], y: &[u8]) -> Secret<u64> {
    let matrix = params.tree.expand(sigma, y);
    let (top, bottom) = matrix.split_at(params.rows);
    let fetched = fetch(top, sets);
    Secret::from_fn(params.sets(), |j| {
        let rows = &fetched[j / 8 * params.weight..][..params.weight];
        rows.iter().fold(bottom[j], |sum, row| sum ^ row[j % 8])
    })
}

/// Looks for the candidate with the tag tau. It hashes every candidate, eight at a time.
struct TagSearch<'a> {
    params: &'a Params,
    h_salt: [u64; 8],
    tau: [u64; 6],
    batch: [u64x8; 3],
    waiting: usize,
    /// For each lane: all ones if it has seen the tag, and the message that had it.
    hit: u64x8,
    message: [u64x8; 3],
}

impl<'a> TagSearch<'a> {
    fn new(params: &'a Params, h_salt: [u64; 8], tau: [u64; 6]) -> Self {
        let zero = u64x8::splat(0);
        Self { params, h_salt, tau, batch: [zero; 3], waiting: 0, hit: zero, message: [zero; 3] }
    }

    fn push(&mut self, candidate: Message) {
        for (words, word) in self.batch.iter_mut().zip(message_words(candidate)) {
            words[self.waiting] = word;
        }
        self.waiting = (self.waiting + 1) % 8;
        if self.waiting == 0 {
            self.test_batch();
        }
    }

    fn test_batch(&mut self) {
        let tags = tags(self.params, &self.h_salt, &self.batch);
        let differences = tags.iter().zip(self.tau).map(|(&tag, tau)| tag ^ u64x8::splat(tau));
        let difference = black_box(differences.fold(u64x8::splat(0), |any, word| any | word));
        let hit = opaque(difference.simd_eq(u64x8::splat(0)));
        self.message = from_fn(|i| select(hit, self.batch[i], self.message[i]));
        self.hit |= hit;
    }

    /// Returns the message and all ones, or the zero message and zero if no candidate had the tag.
    fn finish(mut self) -> (Message, u64) {
        self.test_batch();
        let words = self.message.map(|lanes| {
            (0..8).fold(0, |word, lane| select(black_box(self.hit[lane]), lanes[lane], word))
        });
        let symbols: [u32; 6] = from_fn(|g| (words[g / 2] >> (32 * (g % 2))) as u32);
        (Message::load_or_default(&symbols), self.hit.reduce_or())
    }
}

pub fn decapsulate(params: &Params, recipient: &Recipient, ct: &[u8]) -> Option<[u64; 4]> {
    if ct.len() != ciphertext_len(params) {
        return None;
    }
    let (key, accepted) = decrypt_and_check(params, recipient, ct);
    accepted.then_some(key)
}

/// All of Decaps but its final decision. It does the same work whether or not it finds the
/// message, or each query could show an attacker a parity of a secret set.
pub fn decrypt_and_check(params: &Params, recipient: &Recipient, ct: &[u8]) -> ([u64; 4], bool) {
    let salt: [u64; 4] = to_words(ct);
    let tau: [u64; 6] = to_words(&ct[32..]);
    let r0: [u64; 6] = to_words(&ct[80..]);
    let h_salt = concat(&[&recipient.h, &salt]);

    let inner_code = InnerCode::derive(&params.code, params.sets_per_block, &r0);
    let received = noisy_codeword(params, &recipient.sets, &r0[..4], &ct[CT_HEADER..]);
    let mut search = TagSearch::new(params, h_salt, tau);
    params.code.decode(&inner_code, &received, &mut |candidate| search.push(candidate));
    let (m, found) = search.finish();

    let hashed = hash_message(params, &h_salt, m);
    let (again, aborted) = encrypt(params, &recipient.pk, m, &hashed, &r0, &inner_code);
    let difference = again.iter().zip(ct).fold(0, |any, (a, b)| any | (a ^ b));
    let reject = black_box(difference | !found as u8 | aborted as u8);
    (hashed.key, reject == 0)
}
