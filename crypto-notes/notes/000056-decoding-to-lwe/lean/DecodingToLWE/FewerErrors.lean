import DecodingToLWE.Statements
import OneHardCode.Statements
import Shared.Cryptography.Indist
import Shared.LinearAlgebra.GrowthTactic

/-! # The one fact that comes from the companion note 000057

Corollary 7.4 of the note *one-hard-code-suffices* says that if decoding N ^ b errors is exponentially hard, then decoding far fewer errors
is still polynomially hard. This file puts it in the words of the present paper: Exp-Decoding implies All-Weights. -/

namespace DecodingToLWE
open Cryptography Filter

/-- Half of the exponent pays for rounding a size down. -/
theorem rpow_le_floor_rpow {x : ℝ} (large : 1 ≤ x) : (2 : ℝ) ^ x ≤ ⌊(2 : ℝ) ^ (x + x)⌋₊ := by
  have two : (2 : ℝ) ≤ 2 ^ x := (Real.rpow_one 2).ge.trans (Real.rpow_le_rpow_of_exponent_le one_le_two large)
  rw [Real.rpow_add two_pos]
  generalize (2 : ℝ) ^ x = y at two
  linarith [Nat.lt_floor_add_one (y * y), mul_le_mul_of_nonneg_left two (show 0 ≤ y by linarith)]

/-- **Exp-Decoding implies All-Weights,** by the companion note's corollary. -/
theorem ExpDecoding.allWeights (h : ExpDecoding .classical) (fewer : OneHardCode.FewerErrors) : AllWeights .classical := by
  obtain ⟨b, ⟨b0, b1⟩, γ, pos, hard⟩ := h
  have half : 0 < γ / 2 := half_pos pos
  have large : ∀ᶠ N : ℕ in atTop, 1 ≤ γ / 2 * (N : ℝ) ^ b := by generalize γ / 2 = c at half; growth
  obtain ⟨-, allWeights⟩ := fewer b (γ / 2) b0 b1 half <| by
    filter_upwards [hard, large] with N hard large
    have size := rpow_le_floor_rpow large
    rw [← add_mul, add_halves] at size
    refine Cryptography.Unpredictable.mono hard (Nat.floor_le_of_le size) ?_
    rw [Real.rpow_neg zero_le_two, one_div]
    exact inv_anti₀ (by positivity) size
  rintro δ ⟨δ0, δ1⟩ c
  have few : ∀ᶠ N : ℕ in atTop, 2 * ⌈(N : ℝ) ^ δ⌉₊ ≤ N := by growth
  filter_upwards [allWeights δ δ0 c, few] with N hard few
  exact hard _ (Nat.le_ceil _) (by omega)

end DecodingToLWE
