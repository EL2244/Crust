//! Sorting and reading memory, with branches and addresses that depend only on lengths.
//!
//! The sorting networks are Batcher's bitonic ones.

use crate::secret::Secret;
use crate::shake::eight_from;
use std::arch::x86_64::_mm512_permutex2var_epi32;
use std::array::from_fn;
use std::hint::black_box;
use std::ops::{BitAnd, BitXor};
use std::simd::prelude::*;

/// A mask as a vector of all-one and all-zero words, which the compiler cannot see through. It
/// could otherwise turn a secret mask into a masked load or store.
#[inline(always)]
pub fn opaque(mask: mask64x8) -> u64x8 {
    black_box(mask.to_simd().cast())
}

/// The same for words of 32 bits.
#[inline(always)]
pub fn opaque32<const N: usize>(mask: Mask<i32, N>) -> Simd<u32, N> {
    black_box(mask.to_simd().cast())
}

/// The bits of `one` where the mask has a one, and of `zero` elsewhere.
#[inline(always)]
pub fn select<T: Copy + BitAnd<Output = T> + BitXor<Output = T>>(mask: T, one: T, zero: T) -> T {
    zero ^ ((zero ^ one) & mask)
}

/// Applies `f` to the pairs of entries at distance N/2, then N/4, and so on down to 1. This is
/// the wiring of both the bitonic merge and the Walsh-Hadamard transform.
#[inline(always)]
pub fn butterflies<T: Copy, const N: usize>(mut t: [T; N], f: impl Fn(T, T) -> (T, T)) -> [T; N] {
    for layer in (0..N.ilog2()).rev() {
        let distance = 1 << layer;
        for pair in 0..N / 2 {
            let i = pair / distance * 2 * distance + pair % distance;
            (t[i], t[i + distance]) = f(t[i], t[i + distance]);
        }
    }
    t
}

// ---- Lists side by side: every lane of the vectors is a list of its own.

/// The first log2(N) layers of a bitonic merge, on N entries at a time in registers.
#[inline(always)]
fn merge_layers<T: SimdOrd + Copy, const RISING: bool, const N: usize>(list: &mut [T]) {
    let stride = list.len() / N;
    for i in 0..stride {
        let entries: [T; N] = butterflies(from_fn(|j| list[i + j * stride]), |a: T, b| {
            let (min, max) = (a.simd_min(b), a.simd_max(b));
            if RISING {
                (min, max)
            } else {
                (max, min)
            }
        });
        for j in 0..N {
            list[i + j * stride] = entries[j];
        }
    }
}

/// Sorts a list that falls and then rises, or rises and then falls.
fn merge<T: SimdOrd + Copy, const RISING: bool>(list: &mut [T]) {
    match list.len() {
        1 => (),
        2 => merge_layers::<T, RISING, 2>(list),
        4 => merge_layers::<T, RISING, 4>(list),
        8 => merge_layers::<T, RISING, 8>(list),
        16 => merge_layers::<T, RISING, 16>(list),
        len => {
            merge_layers::<T, RISING, 8>(list);
            list.chunks_mut(len / 8).for_each(merge::<T, RISING>);
        }
    }
}

/// Sorts a list whose runs of length `run` already fall and rise in turn.
fn sort<T: SimdOrd + Copy, const RISING: bool>(list: &mut [T], run: usize) {
    if list.len() > run {
        let (first, second) = list.split_at_mut(list.len() / 2);
        sort::<T, false>(first, run);
        sort::<T, true>(second, run);
        merge::<T, RISING>(list);
    }
}

/// The largest `keep` of entry(0), ..., entry(total - 1), in falling order. Both numbers are
/// powers of two, and the runs of length `run` must fall and rise in turn.
pub fn largest<T: SimdOrd + Copy + Default>(
    keep: usize,
    total: usize,
    run: usize,
    entry: impl Fn(usize) -> T,
) -> Secret<T> {
    let mut best = Secret::<T>::zeros(keep);
    let mut next = Secret::<T>::zeros(keep);
    for first in (0..total).step_by(keep) {
        for (i, x) in next.iter_mut().enumerate() {
            *x = entry(first + i);
        }
        sort::<T, true>(&mut next, run);
        for (x, &y) in best.iter_mut().zip(next.iter()) {
            *x = x.simd_max(y);
        }
        merge::<T, false>(&mut best);
    }
    best
}

// ---- Reading many entries of a large table

/// Eight records. In an array of slots, lane l of slot i is record number l * len + i.
#[derive(Clone, Copy, Default)]
struct Slot {
    key: u64x8,
    value: u64x8,
}

impl Slot {
    /// Takes the records of `other` in the lanes of the mask.
    #[inline(always)]
    fn replace(&mut self, mask: u64x8, other: Slot) {
        self.key = select(mask, other.key, self.key);
        self.value = select(mask, other.value, self.value);
    }
}

/// A bitonic merge within each lane.
fn merge_lanes(slots: &mut [Slot], falling: mask64x8) {
    if slots.len() > 1 {
        let (first, second) = slots.split_at_mut(slots.len() / 2);
        for (a, b) in first.iter_mut().zip(second.iter_mut()) {
            let (swap, old_a) = (opaque(a.key.simd_gt(b.key) ^ falling), *a);
            a.replace(swap, *b);
            b.replace(swap, old_a);
        }
        merge_lanes(first, falling);
        merge_lanes(second, falling);
    }
}

fn sort_lanes(slots: &mut [Slot], falling: mask64x8) {
    if slots.len() > 1 {
        let (first, second) = slots.split_at_mut(slots.len() / 2);
        sort_lanes(first, falling);
        sort_lanes(second, !falling);
        merge_lanes(slots, falling);
    }
}

/// Sorts all records by rising key: first each lane, and then groups of 2, 4 and 8 lanes.
fn sort_records(slots: &mut [Slot]) {
    let lanes_with =
        |bit: usize| (eight_from(0) & u64x8::splat(bit as u64)).simd_ne(u64x8::splat(0));
    sort_lanes(slots, lanes_with(1));
    for group in [2, 4, 8] {
        for distance in [4, 2, 1].into_iter().filter(|&distance| distance < group) {
            let across = |x: u64x8| u64x8::from_array(from_fn(|lane| x[lane ^ distance]));
            let wants_larger = lanes_with(group) ^ lanes_with(distance);
            for slot in slots.iter_mut() {
                let partner = Slot { key: across(slot.key), value: across(slot.value) };
                slot.replace(opaque(slot.key.simd_gt(partner.key) ^ wants_larger), partner);
            }
        }
        merge_lanes(slots, lanes_with(group));
    }
}

/// The entries of `table` at secret indices. The table's length is a multiple of eight.
///
/// The entries and the requests for them are sorted together, so that each entry stands just
/// before its requests. Each request copies the last entry before it, and a second sort takes
/// everything back to where it came from.
pub fn fetch(table: &[u64], indices: &[u64x8]) -> Secret<u64x8> {
    // A key is 32 bits of index, one bit that marks a request, and the record's original number.
    const REQUEST: u64x8 = u64x8::splat(1 << 31);
    const ZERO: u64x8 = u64x8::splat(0);
    let table_slots = table.len() / 8;
    let len = (table_slots + indices.len()).next_power_of_two();
    let mut slots = Secret::from_fn(len, |i| {
        let number = eight_from(0) * u64x8::splat(len as u64) + u64x8::splat(i as u64);
        if i < table_slots {
            let value = u64x8::from_slice(&table[8 * i..]);
            Slot { key: (eight_from(8 * i) << 32) | number, value }
        } else {
            // The padding asks for entry 0.
            let index = indices.get(i - table_slots).copied().unwrap_or(ZERO);
            Slot { key: (index << 32) | REQUEST | number, value: ZERO }
        }
    });
    sort_records(&mut slots);

    // Find the last entry in each lane, and from these the last entry before each lane.
    let is_entry = |slot: &Slot| opaque((slot.key & REQUEST).simd_eq(ZERO));
    let (mut has_entry, mut last, mut current) = (ZERO, ZERO, ZERO);
    for slot in slots.iter() {
        let mask = is_entry(slot);
        has_entry |= mask;
        last = select(mask, slot.value, last);
    }
    for lane in 1..8 {
        current[lane] = select(has_entry[lane - 1], last[lane - 1], current[lane - 1]);
    }

    for slot in slots.iter_mut() {
        current = select(is_entry(slot), slot.value, current);
        *slot = Slot { key: slot.key & (REQUEST - u64x8::splat(1)), value: current };
    }
    sort_records(&mut slots);
    Secret::from_fn(indices.len(), |i| slots[table_slots + i].value)
}

// ---- Reading sixteen entries of a small table

/// Sixteen secret indices, prepared for use on many tables of one length.
pub struct Lookup {
    indices: u32x16,
    /// For each stretch of 32 entries, the lanes whose index lies in it.
    masks: Secret<u32x16>,
}

impl Lookup {
    pub fn new(indices: u32x16, table_len: usize) -> Self {
        let mask = |stretch| opaque32((indices >> 5).simd_eq(u32x16::splat(stretch as u32)));
        Self { indices, masks: Secret::from_fn(table_len / 32, mask) }
    }

    /// Passes the whole table through the registers, and keeps the entries at the indices.
    #[inline(always)]
    pub fn read(&self, table: &[u32x16]) -> u32x16 {
        let mut entries = u32x16::splat(0);
        for (stretch, &mask) in table.chunks_exact(2).zip(self.masks.iter()) {
            let (low, high) = (stretch[0].into(), stretch[1].into());
            // SAFETY: the crate is compiled only for processors with AVX-512.
            let picked = unsafe { _mm512_permutex2var_epi32(low, self.indices.into(), high) };
            entries |= u32x16::from(picked) & mask;
        }
        entries
    }
}
