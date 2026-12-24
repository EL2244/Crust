//! Gauss(ν), the discrete Gaussian sampler (SPEC.md §7). Every draw scans a whole table.

use crate::ct::Choice;
use crate::hash::Stream;

/// The next 16 bytes, as an integer.
pub fn coin(coins: &mut Stream) -> u128 {
    let mut bytes = [0; 16];
    coins.fill(&mut bytes);
    u128::from_le_bytes(bytes)
}

/// A draw from the distribution whose nonzero θᵢ are `tails`.
pub fn sample(tails: &[u128], coins: &mut Stream) -> i32 {
    let u = coin(coins);
    let mut size = 0;
    for i in 0..tails.len() {
        // Both numbers are below 2¹²⁷, so the top bit of the difference says which is the smaller.
        size += ((u >> 1).wrapping_sub(tails[i]) >> 127) as i64;
    }
    Choice::odd(u as u64).select(-size, size) as i32
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;
    use crate::tables::Z_TAILS;

    /// Real coins hardly ever come near a threshold, so the thresholds are put around the coin.
    #[test]
    fn every_threshold_counts_and_the_comparison_is_strict() {
        for tag in 0..8 {
            let u = coin(&mut xof(tag, &[]));
            let sign = if u.is_multiple_of(2) { 1 } else { -1 };
            for above in 0..=Z_TAILS.len() {
                let mut tails = [u / 2; Z_TAILS.len()];
                tails[..above].fill(u / 2 + 1);
                assert_eq!(sample(&tails, &mut xof(tag, &[])), sign * above as i32);
            }
        }
    }
}
