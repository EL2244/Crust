import MerklePuzzles.Statements
import Shared.LinearAlgebra.MatrixMultiplication

/-!
# The ranges of the exponents are not empty

Each threshold lies below the textbook exponent, and above its threshold each security exponent exceeds 1. This needs no
hypothesis on `ω`.
-/

namespace MerklePuzzles

/-- The upper bound is Strassen's. -/
theorem omega_range : 2 ≤ ω ∧ ω < 3 := by
  refine ⟨Shared.two_le_matMulExponent .., (Shared.matMulExponent_le_logb_seven ..).trans_lt ?_⟩
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
  norm_num

/-- Theorem 11.2 allows some `E > 1`. -/
theorem sums_have_gap {τ : ℝ} (hard : 7 / 4 < τ) : 1 < sumExponent τ :=
  (one_lt_div (by linarith)).2 (by linarith)

/-- Theorem 12.3 allows some `τ`, and for each of them some `E > 1`. -/
theorem triangles_have_gap :
    (18 - 2 * ω) / (7 - ω) < 3 ∧ ∀ τ, (18 - 2 * ω) / (7 - ω) < τ → 1 < triangleExponent τ := by
  obtain ⟨two, three⟩ := omega_range
  simp only [div_lt_iff₀ (show 0 < 7 - ω by linarith)]
  refine ⟨by linarith, fun τ hard => ?_⟩
  have : (3 - τ) * (6 - ω) / (2 * (τ - ω)) < 1 / 2 := (div_lt_iff₀ (by nlinarith)).2 (by linarith)
  rw [triangleExponent]
  linarith

/-- So do Theorems 12.4 and 12.5, with `γ` in place of `τ`. -/
theorem cliques_have_gap :
    (12 - ω) / (15 - 2 * ω) < 1 ∧ ∀ γ, (12 - ω) / (15 - 2 * ω) < γ → 1 < cliqueExponent γ := by
  obtain ⟨two, three⟩ := omega_range
  simp only [div_lt_iff₀ (show 0 < 15 - 2 * ω by linarith)]
  refine ⟨by linarith, fun γ hard => ?_⟩
  have : 2 * (1 - γ) * (6 - ω) / (3 * γ - ω) < 1 := (div_lt_iff₀ (by nlinarith)).2 (by linarith)
  rw [cliqueExponent]
  linarith

end MerklePuzzles
