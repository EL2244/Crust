//! The walk (SPEC.md §7, step 3), whose step is Gärtner's (ePrint 2024/2052, §3.2).
//!
//! For each set bit j of the challenge, the state gains ±Xʲ·V, which makes c\[j\] odd. The sign is
//! chosen, or the attempt dropped, with odds that leave the state Gaussian about the origin. So
//! where the walk ends does not depend on V (proofs.md, Lemma 5).

use std::ops::{Add, Mul, Sub};

use super::gauss::coin;
use super::state::State;
use crate::ct::Choice;
use crate::expand::Challenge;
use crate::hash::Stream;
use crate::params::{MU_BITS, TESTS};
use crate::tables::DECAY_FACTORS;
use crate::u256::U256;

/// The number of terms in each alternating series.
const TERMS: usize = 24;

/// Walks to the challenge, and says whether the attempt survived.
///
/// It takes every step, with a length of zero where the bit is clear, and gives one verdict.
pub fn walk(state: &mut State, movement: &State, challenge: &Challenge, coins: &mut Stream) -> Choice {
    let norm = movement.inner_product(movement);
    let mut direction = movement.clone();
    let mut survived = Choice::TRUE;

    for j in 0..TESTS {
        let projection = state.inner_product(&direction);
        let odds = Odds::new(projection, norm);
        let u = Fraction(coin(coins)) * odds.total;

        let outwards = Choice::negative(projection).select(-1, 1);
        let step = u.is_below(odds.away).select(outwards, -outwards);
        let bit = challenge.bit(j);
        survived = survived & (!bit | u.is_below(odds.away + odds.back));

        state.add_multiple(bit.select(step, 0) as i32, &direction);
        direction.multiply_by_x();
    }
    survived
}

/// The odds of one step. Each is the specification's number times exp(−N/2S), which keeps it and
/// all of its terms below 1.
struct Odds {
    /// The weight of stepping away from the origin.
    away: Fraction,
    /// The weight of stepping towards it.
    back: Fraction,
    /// μ. Whatever is left of this is the weight of dropping the attempt.
    total: Fraction,
}

impl Odds {
    /// Takes I = ⟨y, Xʲ·V⟩ and N = ⟨V, V⟩, which are both secret.
    fn new(projection: i64, norm: i64) -> Self {
        let size = Choice::negative(projection).select(-projection, projection);
        let is_central = Choice::negative(projection - norm) & !Choice::negative(projection + norm);

        // With the extra factor, g(n) = exp(−((n² + 1)·N + 2n·|I|)/2S).
        let one = decay(norm);
        let away = alternating_sum(decay(2 * (norm + size)), one);
        // Away from the centre this exponent is negative, and the meaningless sum is not selected.
        let central_back = alternating_sum(decay(2 * (norm - size)), one);
        Self {
            away,
            back: Fraction::select(is_central, central_back, one - away),
            total: one + Fraction(one.0 >> MU_BITS),
        }
    }
}

/// g(1) − g(2) + … − g(24), or the same for negative n, from g(±1) and g(0).
fn alternating_sum(first: Fraction, zeroth: Fraction) -> Fraction {
    // The exponent is quadratic in n, so the ratios of successive terms form a geometric sequence.
    let ratio_of_ratios = zeroth * zeroth;
    let mut sum = Fraction(0);
    let mut term = first;
    let mut ratio = first * zeroth;
    for n in 0..TERMS {
        sum = if n % 2 == 0 { sum + term } else { sum - term };
        term = term * ratio;
        ratio = ratio * ratio_of_ratios;
    }
    sum
}

/// exp(−t/2S), as a product with one factor for each bit of t.
fn decay(t: i64) -> Fraction {
    let mut product = Fraction::ALMOST_ONE;
    for i in 0..DECAY_FACTORS.len() {
        let bit = Choice::odd(t as u64 >> i);
        product = product * Fraction::select(bit, Fraction(DECAY_FACTORS[i]), Fraction::ALMOST_ONE);
    }
    product
}

/// A secret number modulo 1, as a multiple of 2⁻¹²⁸.
#[derive(Clone, Copy)]
struct Fraction(u128);

impl Fraction {
    const ALMOST_ONE: Self = Self(u128::MAX);

    fn select(choice: Choice, if_true: Self, if_false: Self) -> Self {
        Self(choice.select_u128(if_true.0, if_false.0))
    }

    fn is_below(self, other: Self) -> Choice {
        let difference = U256::from(self.0) - U256::from(other.0);
        Choice::negative(difference.high as i64)
    }
}

impl Add for Fraction {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        Self(self.0.wrapping_add(other.0))
    }
}

impl Sub for Fraction {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        Self(self.0.wrapping_sub(other.0))
    }
}

impl Mul for Fraction {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        Self(U256::product(self.0, other.0).high)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;
    use crate::keys::SecretKey;

    /// Whole proofs would hardly ever show a small error in these odds, so they are checked
    /// separately. SPEC.md asks for 2⁻¹¹⁴.
    #[test]
    fn odds_are_within_two_to_the_minus_120() {
        let lines = include_str!("../../vectors/odds.txt").lines();
        let mut checked = 0;
        for line in lines.filter(|line| !line.starts_with('#')) {
            let fields: Vec<_> = line.split(' ').collect();
            assert_eq!(fields.len(), 5);
            let odds = Odds::new(fields[0].parse().unwrap(), fields[1].parse().unwrap());
            for (ours, exact) in [odds.away, odds.back, odds.total].iter().zip(&fields[2..]) {
                let exact = u128::from_str_radix(exact, 16).unwrap();
                assert!(ours.0.abs_diff(exact) < 1 << 8, "{line}");
            }
            checked += 1;
        }
        assert_eq!(checked, 138);
    }

    /// At I = 0 both directions have the same odds, and only the rule ε = 1 fixes the proof.
    #[test]
    fn from_the_origin_away_is_along_the_move() {
        let movement = SecretKey::from_seed(&[0; 32]).movement.clone();
        let mut origin = movement.clone();
        origin.add_multiple(-1, &movement);
        let mut bits = [0; TESTS / 8];
        bits[0] = 1;

        let odds = Odds::new(0, movement.inner_product(&movement));
        let mut steps = Vec::new();
        for tag in 0..8 {
            let away = (Fraction(coin(&mut xof(tag, &[]))) * odds.total).0 < odds.away.0;
            let mut state = origin.clone();
            walk(&mut state, &movement, &Challenge(bits), &mut xof(tag, &[]));
            assert_eq!(state.response.c[0], if away { 1 } else { -1 });
            steps.push(away);
        }
        assert!(steps.contains(&true) && steps.contains(&false));
    }

    #[test]
    fn a_series_starts_from_zero_and_has_an_even_number_of_terms() {
        assert_eq!(alternating_sum(Fraction(0), Fraction(0)).0, 0);
        assert!(alternating_sum(Fraction::ALMOST_ONE, Fraction::ALMOST_ONE).0 < 1 << 16);
    }
}
