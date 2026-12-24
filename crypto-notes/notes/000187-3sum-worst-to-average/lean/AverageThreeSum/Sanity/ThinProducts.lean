import AverageThreeSum.Graphs.Bilinear

/-!
# The hypothesis on matrix products is the usual one

`ThinProducts α` holds on an interval that contains 0 and, by `ThinProducts.le_one`, ends at 1 or before. It reaches 1
exactly if the exponent `ω` of square products is 2. The loss `2 + 6 / α` for triangles would then be 8.

That the interval contains a positive number is proved in `Graphs/Coppersmith`.
-/

namespace AverageThreeSum
open Shared Filter

/-- A column times a row. -/
theorem thinProducts_zero : ThinProducts 0 :=
  ((ExponentAtMost.id.mul ExponentAtMost.id).mono (by norm_num)).of_le fun n => (matMulRank_le ℚ ..).trans (by simp)

theorem ThinProducts.thinner {α β : ℝ} (h : ThinProducts α) (le : β ≤ α) : ThinProducts β := fun δ pos => by
  filter_upwards [h δ pos, eventually_ge_atTop 1] with n bound one
  have narrower := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) le)
  exact (Nat.cast_le.2 (matMulRank_mono ℚ le_rfl narrower le_rfl)).trans bound

theorem thinProducts_one_iff : ThinProducts 1 ↔ matMulExponent ℚ = 2 := by
  have square : ThinProducts 1 ↔ ExponentAtMost (fun n => matMulRank ℚ n n n) 2 :=
    iff_of_eq (congrArg (ExponentAtMost · 2) (funext fun n => congrArg (matMulRank ℚ n · n) (by simp)))
  rw [square]
  constructor
  · refine fun h => le_antisymm (le_of_forall_pos_le_add fun δ pos => ?_) (two_le_matMulExponent ℚ)
    obtain ⟨m, large, rank⟩ := ((eventually_gt_atTop 1).and (h δ pos)).exists
    exact matMulExponent_le ℚ large rank
  · refine fun two => .of_forall_pos fun δ pos => ?_
    obtain ⟨C, positive, rank⟩ := exists_matMulRank_le_of_lt ℚ (τ := 2 + δ) (by linarith)
    refine .of_le_mul C fun δ' _ => (eventually_ge_atTop 1).mono fun n one => (rank n).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) (by linarith)) positive.le

end AverageThreeSum
