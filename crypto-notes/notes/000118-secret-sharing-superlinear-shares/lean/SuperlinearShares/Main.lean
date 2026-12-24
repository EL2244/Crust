import SuperlinearShares.Superlinear
import SuperlinearShares.Explicit
import SuperlinearShares.Plane.Grid
import SuperlinearShares.Sanity
import SuperlinearShares.Side.ForbiddenGraph
import SuperlinearShares.Side.LatinSquare
import SuperlinearShares.Side.SimpleSchemes
import SuperlinearShares.Side.Slices

/-!
# The theorems of the introduction

They follow from the exact statements of Part II.
-/

namespace SuperlinearShares

open Filter Finset

/-- A bound on the total entropy, for one bit and no errors, bounds the average size in every perfect scheme. -/
theorem needsOnAverage_of_total {Γ : ∀ n, AccessStructure (Fin n)} {c : ℝ} (pos : 0 < c) {loss : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, NeedsInTotal (Γ n) 1 (c * 1 ^ 2 * (n ^ 2 * log₂ n / loss n))) :
    NeedsOnAverage Γ fun n => n * log₂ n / loss n := by
  refine ⟨c, pos, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n needs hn K σ perfect
  rw [le_div_iff₀ (Nat.cast_pos.2 hn)]
  exact le_trans (le_of_eq (by ring)) (needs.le_totalSize perfect)

/-- **Theorem 1.1**, first part. -/
theorem superlinear_bound : SuperlinearBound :=
  have ⟨Γ, _, pos, bound⟩ := superlinear_bound_with_errors
  ⟨Γ, needsOnAverage_of_total pos (bound 1 one_pos le_rfl)⟩

/-- **Theorem 1.1**, second part. -/
theorem explicit_bound : ExplicitBound :=
  have ⟨Γ, explicit, _, pos, bound⟩ := explicit_bound_with_errors
  ⟨Γ, explicit, needsOnAverage_of_total pos (bound 1 one_pos le_rfl)⟩

/-- **Theorem 1.2**, first part. The second part is `hard_graphs`. -/
theorem points_and_lines_in_bits : PointsAndLinesInBits := fun P L E lines incident _ σ uniform perfect =>
  Scheme.secretEntropy_of_bits uniform ▸
    (points_and_lines P L E lines incident _ σ perfect).trans (sum_le_sum fun v _ => σ.shareEntropy_le_shareSize v)

end SuperlinearShares
