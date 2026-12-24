//! Fan: layers 3 to 6 split one response, with a polynomial challenge, into 128 with integer ones.
//!
//! Each layer encrypts its secret with zeros between the coefficients. Multiplying by the challenge
//! then leaves the products with its r parts in different places, from which they can be gathered
//! (proofs.md, Lemma 4).

use crate::ct::RangeChecks;
use crate::keys::PublicKey;
use crate::params::{FAN_LAYERS, FanLayer, MAX_QUOTIENT, RANKS, SCALE_BITS};
use crate::ring::{DEGREE, Poly, Residues};

impl FanLayer {
    /// Sets part `to` of `target` to part `from` of `source`. Part a of f holds the coefficients
    /// that Pₐ(f) keeps (SPEC.md §3).
    pub fn copy_part(self, source: &Poly, from: usize, target: &mut Poly, to: usize) {
        let period = self.radix * self.stride;
        for run in 0..DEGREE / period {
            let (from, to) = (run * period + from * self.stride, run * period + to * self.stride);
            for k in 0..self.stride {
                target[to + k] = source[from + k];
            }
        }
    }
}

/// c⁽ʲ⁾, the share of the challenge that response `j` of `stride` answers.
fn challenge_share(c: &Poly, j: usize, stride: usize) -> Poly {
    let mut share = [0; DEGREE];
    for n in 0..DEGREE / stride {
        share[n * stride] = c[j + n * stride];
    }
    share
}

/// h(j, τ), the number of odd coefficients in that share.
///
/// The walk moved each of these by one, and the secrets and noises are ternary. So this bounds how
/// far the walk moved anything that belongs to response `j`, and is the width of its guard bands.
fn guard_band(c: &Poly, j: usize, stride: usize) -> i32 {
    let mut count = 0;
    for n in 0..DEGREE / stride {
        count += c[j + n * stride] & 1;
    }
    count
}

/// ⌊φ/Δ⌋. The guard requires the remainders to keep `band` from the ends of Δ.
pub(super) fn round(phase: &Residues, band: i32, guard: &mut RangeChecks) -> Poly {
    const SCALE: i32 = 33_554_432;
    const _: () = assert!(SCALE == 1 << SCALE_BITS);
    for n in 0..DEGREE {
        guard.keeps_from_ends((phase[n] & (SCALE as i64 - 1)) as i32, band, SCALE);
    }
    let mut rounded = [0; DEGREE];
    for n in 0..DEGREE {
        rounded[n] = (phase[n] >> SCALE_BITS) as i32;
    }
    rounded
}

/// Fan(c, z), which returns z₀, …, z₁₂₇. It makes the first two checks of the prover's guard.
pub fn fan(key: &PublicKey, c: &Poly, z: Vec<Poly>, guard: &mut RangeChecks) -> Vec<Vec<Poly>> {
    let mut responses = Vec::new();
    responses.push(z);
    for i in 0..4 {
        responses = fan_layer(key, FAN_LAYERS[i], c, &responses, guard);
    }
    responses
}

fn fan_layer(
    key: &PublicKey,
    layer: FanLayer,
    c: &Poly,
    responses: &[Vec<Poly>],
    guard: &mut RangeChecks,
) -> Vec<Vec<Poly>> {
    let (radix, stride) = (layer.radix, layer.stride);
    let mut children = vec![Vec::new(); radix * stride];
    for j in 0..stride {
        let phase = key.phase(layer.number - 1, challenge_share(c, j, stride), &responses[j]);
        let rounded = round_all(&phase, guard_band(c, j, stride), guard);
        for d in 0..radix {
            let band = guard_band(c, j + d * stride, radix * stride);
            children[j + d * stride] = gather(layer, &rounded, d, band, guard);
        }
    }
    children
}

fn round_all(phase: &[Residues], band: i32, guard: &mut RangeChecks) -> Vec<Poly> {
    let mut rounded = Vec::with_capacity(phase.len());
    for row in 0..phase.len() {
        rounded.push(round(&phase[row], band, guard));
    }
    rounded
}

/// Σₐ X^(aτ)·P_d(ζₐ), where ζ₀, ζ₁, … are the blocks of `rounded`. The guard requires it to keep
/// `band` from the ends of p.
fn gather(layer: FanLayer, rounded: &[Poly], d: usize, band: i32, guard: &mut RangeChecks) -> Vec<Poly> {
    let rank = RANKS[layer.number];
    let mut child = Vec::with_capacity(rank);
    for i in 0..rank {
        let mut element = [0; DEGREE];
        for a in 0..layer.radix {
            layer.copy_part(&rounded[a * rank + i], d, &mut element, a);
        }
        for n in 0..DEGREE {
            guard.keeps_from_ends(element[n], band, MAX_QUOTIENT);
        }
        child.push(element);
    }
    child
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::PRIME;

    /// SPEC.md §5 says so, and no test vector reaches it.
    #[test]
    fn the_quotient_can_equal_p() {
        let rounded = round(&[PRIME - 1; DEGREE], 0, &mut RangeChecks::new());
        assert_eq!(rounded, [MAX_QUOTIENT; DEGREE]);
    }

    #[test]
    fn the_guard_on_rounding_reads_each_place_up_to_its_band() {
        let scale = 1 << SCALE_BITS;
        for place in [0, DEGREE / 2, DEGREE - 1] {
            for (low, passes) in [(2, false), (3, true), (scale - 4, true), (scale - 3, false)] {
                let (mut phase, mut guard) = ([scale / 2; DEGREE], RangeChecks::new());
                phase[place] = 5 * scale + low;
                round(&phase, 3, &mut guard);
                assert_eq!(guard.passed().declassify(), passes);
            }
        }
    }

    #[test]
    fn the_guard_on_quotients_reads_each_place_up_to_its_band() {
        let layer = FAN_LAYERS[0];
        let rows = layer.radix * RANKS[layer.number];
        for (row, place) in [(0, 0), (rows - 1, DEGREE - layer.radix)] {
            for (x, passes) in [(2, false), (3, true), (MAX_QUOTIENT - 4, true), (MAX_QUOTIENT - 3, false)] {
                let (mut rounded, mut guard) = (vec![[100; DEGREE]; rows], RangeChecks::new());
                rounded[row][place] = x;
                gather(layer, &rounded, 0, 3, &mut guard);
                assert_eq!(guard.passed().declassify(), passes);
            }
        }
    }
}
