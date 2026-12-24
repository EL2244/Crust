//! The decoder: from the scores of the six blocks to the list of candidates.
//!
//! A candidate takes symbols from the global lists of three *chosen* blocks. These fix the cosets
//! of the three *other* blocks. Two of those contribute a symbol from the list of their coset,
//! and the last low part is the sum of the five.
//!
//! The loops run over places and ranks, which are public. Which block has which place is secret.

use super::rule::{leading, ranks_in, ranks_of, splits};
use super::scores::{Block, CosetLists};
use super::{Code, InnerCode, Message};
use crate::oblivious::{largest, opaque32, select, Lookup};
use crate::secret::Secret;
use std::array::from_fn;
use std::cmp::Reverse;
use std::hint::black_box;
use std::simd::prelude::*;

/// A network that sorts six entries.
#[rustfmt::skip]
const SORT_SIX: [(usize, usize); 12] = [
    (0, 5), (1, 3), (2, 4), (1, 2), (3, 4), (0, 3), (2, 5), (0, 1), (2, 3), (4, 5), (1, 2), (3, 4),
];

/// The three kinds of list, for the blocks in the order of their places.
struct Lists<'a> {
    code: &'a Code,
    /// The block that has each place.
    blocks: [u32; 6],
    /// The same as masks on a message.
    masks: [Message; 6],
    /// By global rank, a level followed by a symbol. Lane p is for place p.
    global: Secret<u64x8>,
    cosets: [CosetLists; 6],
    /// By deep rank, a level followed by a low part, in the cosets that the first symbols of the
    /// first three places determine. Lane g is for block g.
    deep: Secret<u32x8>,
}

/// What the symbols of the chosen blocks determine. It is linear in these symbols.
#[derive(Clone, Copy, Default)]
struct Partial {
    /// The message, without the low parts of the other blocks.
    message: Message,
    /// The cosets of the three other blocks, and then the sum of the chosen low parts.
    rest: u32x4,
}

impl Code {
    /// Calls `output` on every candidate, given the last L rows of a noisy codeword.
    pub fn decode(&self, inner_code: &InnerCode, rows: &[u64], output: &mut impl FnMut(Message)) {
        let lists = Lists::new(self, inner_code, rows);
        for (chosen, others) in splits() {
            lists.candidates(chosen, others, output);
        }
    }
}

impl<'a> Lists<'a> {
    fn new(code: &'a Code, inner_code: &InnerCode, rows: &[u64]) -> Self {
        let (cosets_per_block, symbol_bits) = (1 << code.high_bits, code.high_bits + code.low_bits);
        let len = rows.len() / 6;
        let mut received: [Block; 6] =
            from_fn(|g| Block::new(code, &inner_code.0[g], &rows[g * len..][..len]));
        let mut cosets: [CosetLists; 6] = from_fn(|g| received[g].coset_lists());

        // The global lists are drawn from the first 64 entries for each coset.
        let mut global = largest(ranks_in(code.global_classes), 64 * cosets_per_block, 1, |i| {
            let (rank, coset) = (i >> code.high_bits, i & (cosets_per_block - 1));
            let entries: [u64; 6] = from_fn(|g| {
                let entry = cosets[g].of_rank(rank)[coset / 16][coset % 16];
                let level = (entry >> code.low_bits) as u64;
                level << symbol_bits | code.symbol(coset as u32, code.low(entry)) as u64
            });
            u64x8::load_or_default(&entries)
        });

        // Sort the blocks by falling first level and then by rising index, with all their lists.
        let mut keys: [u64; 6] = from_fn(|g| (global[0][g] >> symbol_bits) << 3 | (7 - g as u64));
        for (i, j) in SORT_SIX {
            let swap = black_box((keys[i].wrapping_sub(keys[j]) as i64 >> 63) as u64);
            (keys[i], keys[j]) = (select(swap, keys[j], keys[i]), select(swap, keys[i], keys[j]));
            for lanes in global.iter_mut() {
                let (a, b) = (lanes[i], lanes[j]);
                (lanes[i], lanes[j]) = (select(swap, b, a), select(swap, a, b));
            }
            let swap = u32x16::splat(swap as u32);
            let [first, second] = cosets.get_disjoint_mut([i, j]).unwrap();
            for (a, b) in first.entries.iter_mut().zip(second.entries.iter_mut()) {
                (*a, *b) = (select(swap, *b, *a), select(swap, *a, *b));
            }
        }
        let blocks = keys.map(|key| 7 - (key as u32 & 7));
        let lanes = Message::from_array([0, 1, 2, 3, 4, 5, 6, 7]);
        let masks = blocks.map(|g| opaque32(lanes.simd_eq(Message::splat(g))));

        // Score one coset of each block again, for the deep lists.
        let points = from_fn(|place| blocks[place]);
        let values = from_fn(|place| code.high(global[0][place] as u32));
        let whole: [Secret<u32>; 6] = from_fn(|g| {
            received[g].move_coset(code.interpolate(points, values, g as u32));
            received[g].whole_coset()
        });
        let deep = largest(ranks_in(code.deep_classes), 1 << code.low_bits, 1, |i| {
            u32x8::load_or_default(&from_fn::<_, 6, _>(|g| whole[g][i]))
        });

        Self { code, blocks, masks, global, cosets, deep }
    }

    /// The contribution to a candidate of each symbol on the global list of place `chosen[i]`.
    fn contributions(&self, chosen: [usize; 3], i: usize, others: [usize; 3]) -> Secret<Partial> {
        let code = self.code;
        let points = chosen.map(|place| self.blocks[place]);
        let weights = others.map(|place| code.lagrange(points, i, self.blocks[place]));
        Secret::from_fn(self.global.len(), |rank| {
            let entry = self.global[rank][chosen[i]] as u32;
            let (high, low) = (code.high(entry), code.low(entry));
            let cosets = weights.map(|weight| code.multiply(weight, high));
            let mut message = Message::splat(code.symbol(high, low)) & self.masks[chosen[i]];
            for (coset, place) in cosets.into_iter().zip(others) {
                message |= Message::splat(code.symbol(coset, 0)) & self.masks[place];
            }
            Partial { message, rest: u32x4::from_array([cosets[0], cosets[1], cosets[2], low]) }
        })
    }

    /// The candidates for one choice of three places.
    fn candidates(&self, chosen: [usize; 3], others: [usize; 3], output: &mut impl FnMut(Message)) {
        let contributions: [_; 3] = from_fn(|i| self.contributions(chosen, i, others));
        let partial = |ranks: [usize; 3]| {
            let [a, b, c]: [Partial; 3] = from_fn(|i| contributions[i][ranks[i]]);
            Partial { message: a.message ^ b.message ^ c.message, rest: a.rest ^ b.rest ^ c.rest }
        };

        // The triples of global ranks that have admissible completions.
        let mut triples = Vec::new();
        for classes in self.code.global_triples() {
            let a = leading(chosen, classes);
            let completions = self.code.completions(&classes[a..]);
            if a == 3 {
                let entry =
                    |j: usize, rank: usize| (self.deep[rank] & self.masks[others[j]]).reduce_or();
                self.complete(partial([0; 3]), others, &completions, entry, output);
            } else if !completions.is_empty() {
                for i in ranks_of(classes[0]) {
                    for j in ranks_of(classes[1]) {
                        triples
                            .extend(ranks_of(classes[2]).map(|k| ([i, j, k], completions.clone())));
                    }
                }
            }
        }

        // Reading the list of a secret coset takes a pass over all cosets. One pass serves
        // sixteen triples, so we group those that need about as much of their lists.
        triples.sort_by_key(|(_, completions)| Reverse(completions[0]));
        for batch in triples.chunks(16) {
            let partials: [Partial; 16] = from_fn(|lane| partial(batch[lane % batch.len()].0));
            let ranks_needed = ranks_in(batch[0].1[0]);
            let lists: [Secret<u32x16>; 3] = from_fn(|j| {
                let cosets = u32x16::from_array(partials.map(|partial| partial.rest[j]));
                let lookup = Lookup::new(cosets, 1 << self.code.high_bits);
                Secret::from_fn(ranks_needed, |rank| {
                    lookup.read(self.cosets[others[j]].of_rank(rank))
                })
            });
            for (lane, (_, completions)) in batch.iter().enumerate() {
                let entry = |j: usize, rank: usize| lists[j][rank][lane];
                self.complete(partials[lane], others, completions, entry, output);
            }
        }
    }

    /// Supplies the three missing low parts in every admissible way. `entry(j, rank)` reads the
    /// list for the coset of place `others[j]`.
    fn complete(
        &self,
        partial: Partial,
        others: [usize; 3],
        completions: &[usize],
        entry: impl Fn(usize, usize) -> u32,
        output: &mut impl FnMut(Message),
    ) {
        for sixth in 0..3 {
            let (fourth, fifth) = ((sixth + 1) % 3, (sixth + 2) % 3);
            // Every low part is also added to that of the sixth block.
            let sixth_mask = self.masks[others[sixth]];
            let term = |j: usize, rank: usize| {
                Message::splat(self.code.low(entry(j, rank))) & (self.masks[others[j]] | sixth_mask)
            };
            let with_three = partial.message ^ (Message::splat(partial.rest[3]) & sixth_mask);
            for (c4, &classes) in completions.iter().enumerate() {
                for rank in ranks_of(c4) {
                    let with_four = with_three ^ term(fourth, rank);
                    for rank in 0..ranks_in(classes) {
                        output(with_four ^ term(fifth, rank));
                    }
                }
            }
        }
    }
}
