import Mathlib

/-!
# Large sets of residues without three-term progressions

Behrend's theorem gives such sets of natural numbers. Modulo a number so large that sums do not wrap around, they still have
no progressions.
-/

namespace TriangleKeys.Appendix
open Finset Real

variable {n p : ℕ}

theorem exists_threeAPFree_zmod (large : 2 * n < p) :
    ∃ B : Finset (ZMod p), ThreeAPFree (B : Set (ZMod p)) ∧ #B = rothNumberNat n := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero large.ne_zero
  obtain ⟨B, -, size, free⟩ := addRothNumber_spec (Iio (⟨n, by omega⟩ : Fin (p + 1)))
  exact ⟨B, free, size.trans (Fin.addRothNumber_eq_rothNumberNat (Nat.le_of_lt_succ large))⟩

/-- **Behrend's sets** have `Ω(n ^ (1 - δ))` elements. -/
theorem behrend {δ : ℝ} (pos : 0 < δ) (positive : 0 < n) (large : 2 * n < p) :
    ∃ B : Finset (ZMod p), ThreeAPFree (B : Set (ZMod p)) ∧ n ≤ exp (4 / δ) * (n : ℝ) ^ δ * #B := by
  obtain ⟨B, free, size⟩ := exists_threeAPFree_zmod large
  have tangent : 4 * √(log n) - log n * δ ≤ 4 / δ := by
    rw [le_div_iff₀ pos]
    linear_combination sq_nonneg (δ * √(log n) - 2) + δ ^ 2 * sq_sqrt (log_natCast_nonneg n)
  refine ⟨B, free, ?_⟩
  rw [size, rpow_def_of_pos (Nat.cast_pos.2 positive), ← exp_add]
  calc (n : ℝ) = exp (4 * √(log n)) * (n * exp (-4 * √(log n))) := by rw [mul_left_comm, ← exp_add]; simp
    _ ≤ _ := mul_le_mul (exp_le_exp.2 (by linarith)) Behrend.roth_lower_bound (by positivity) (exp_nonneg _)

end TriangleKeys.Appendix
