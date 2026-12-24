import TwoWeak.Definitions.Circuits
import Shared.LinearAlgebra.Estimates

/-! # Tessaro's bound, as a function of the number of factors and of `ε` -/

noncomputable section
namespace TwoWeak.Cascade
variable {m : ℕ} {ε ε' : ℝ}

@[simp] theorem cascadeBound_zero : cascadeBound 0 ε = ε := by simp [cascadeBound]

@[simp] theorem cascadeBound_one : cascadeBound 1 ε = ε := by simp [cascadeBound]

/-- Either the first factor is bad, or it is good and all the others are bad. -/
theorem cascadeBound_succ (m : ℕ) (ε : ℝ) : cascadeBound (m + 1) ε = ε * cascadeBound m ε + (1 - ε) * ε ^ (m + 1) := by
  simp only [cascadeBound]
  push_cast
  ring

/-- The bound changes slowly with `ε`. -/
theorem abs_cascadeBound_sub_le (some : 1 ≤ m) (range : ε ∈ Set.Icc 0 1) (range' : ε' ∈ Set.Icc 0 1) :
    |cascadeBound m ε - cascadeBound m ε'| ≤ 2 * m ^ 2 * |ε - ε'| := by
  have some : (0 : ℝ) ≤ m - 1 := sub_nonneg.2 (by exact_mod_cast some)
  calc _ = |m * (ε ^ m - ε' ^ m) - (m - 1) * (ε ^ (m + 1) - ε' ^ (m + 1))| := by simp only [cascadeBound]; congr 1; ring
    _ ≤ m * |ε ^ m - ε' ^ m| + (m - 1) * |ε ^ (m + 1) - ε' ^ (m + 1)| := (abs_sub _ _).trans_eq <| by
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg some]
    _ ≤ m * (m * |ε - ε'|) + (m - 1) * ((m + 1 : ℕ) * |ε - ε'|) := by
      gcongr <;> exact Real.abs_pow_sub_pow_le_mul ((abs_of_nonneg range.1).trans_le range.2)
        ((abs_of_nonneg range'.1).trans_le range'.2) _
    _ ≤ _ := by push_cast; linarith [abs_nonneg (ε - ε')]

end TwoWeak.Cascade
