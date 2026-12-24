import LayoutProtocol.RowInequalityChecker
/-! Small numbers. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
theorem six_bits : (1 / 2 ^ 149 + 76 * (8 / 2 ^ 128) : ℝ) ≤ bits 118700 ∧
    (1 / 2 ^ 140 + 222 * (8 / 2 ^ 128) : ℝ) ≤ bits 117200 :=
  ⟨le_trans (le_of_eq (by norm_num)) (below_sound (N := 1 + 608 * 2 ^ 21) (D := 2 ^ 149) (by decide +kernel)),
    le_trans (le_of_eq (by norm_num)) (below_sound (N := 1 + 1776 * 2 ^ 12) (D := 2 ^ 140) (by decide +kernel))⟩
theorem round_bits : (5 * 63 / (2 ^ 128 - 64) : ℝ) ≤ bits 119700 ∧ (5 * 31 / (2 ^ 128 - 32) : ℝ) ≤ bits 120700 ∧
    (5 * 1080 / (2 ^ 128 - 1081) : ℝ) ≤ bits 115600 :=
  ⟨le_trans (le_of_eq (by norm_num)) (below_sound (N := 315) (D := 2 ^ 128 - 64) (by decide +kernel)),
    le_trans (le_of_eq (by norm_num)) (below_sound (N := 155) (D := 2 ^ 128 - 32) (by decide +kernel)),
    le_trans (le_of_eq (by norm_num)) (below_sound (N := 5400) (D := 2 ^ 128 - 1081) (by decide +kernel))⟩
end ClaimLayer.LayerProofs
