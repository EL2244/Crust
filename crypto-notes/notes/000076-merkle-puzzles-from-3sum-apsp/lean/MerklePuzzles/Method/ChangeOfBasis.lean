import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.Basic

/-!
# A random change of basis makes independent vectors random

This is step (ii) of the disguise in Lemma 10.6. The paper draws a uniform invertible matrix. We draw a uniform matrix,
which is simpler to sample, and give up a factor 4 for the chance that it is singular.
-/

noncomputable section
namespace MerklePuzzles
open Matrix

variable {F : Type} [Field F] {D d : ℕ}

open Classical in
/-- A uniform matrix is invertible with probability at least 1/4, and it then takes fixed independent vectors to uniform
independent vectors. -/
theorem ex_change_of_basis [Fintype F] {R : Fin D → Fin d → F} (h : LinearIndependent F R) {ψ : (Fin D → Fin d → F) → ℝ}
    (nonneg : ∀ R, 0 ≤ ψ R) (dependent : ∀ R, ¬ LinearIndependent F R → ψ R = 0) :
    (unif (Fin D → Fin d → F)).ex ψ / 4 ≤
      (unif (Matrix (Fin d) (Fin d) F)).ex fun M => if IsUnit M then ψ fun i => M *ᵥ R i else 0 := by
  let θ (R : Fin D → Fin d → F) :=
    (unif (Matrix (Fin d) (Fin d) F)).ex fun M => if IsUnit M then ψ fun i => M *ᵥ R i else 0
  -- The right side is the same for all independent lists, since they differ by a change of basis, and it is zero for
  -- the others. So it is at least its own average.
  have largest (R' : Fin D → Fin d → F) : θ R' ≤ θ R := by
    by_cases h' : LinearIndependent F R'
    · obtain ⟨E, maps⟩ := h.exists_linearEquiv_apply_eq h'
      obtain ⟨T, hT⟩ := exists_unit_mulVec_eq E
      refine le_of_le_of_eq (le_of_eq (Law.ex_congr _ fun M => ?_)) (ex_unif_equiv T.mulRight _)
      show _ = if IsUnit (M * T.val) then ψ fun i => (M * T.val) *ᵥ R i else 0
      simp only [Units.isUnit_mul_units, ← mulVec_mulVec, hT, maps]
    · refine Law.ex_mono _ fun M => ?_
      rw [dependent (fun i => M *ᵥ R' i) fun h => h' (h.of_comp M.mulVecLin)]
      split_ifs
      exacts [nonneg _, le_rfl]
  -- On average, since an invertible matrix takes uniform vectors to uniform vectors:
  have mean : (unif (Fin D → Fin d → F)).ex θ =
      (unif (Matrix (Fin d) (Fin d) F)).pr IsUnit * (unif (Fin D → Fin d → F)).ex ψ := by
    rw [Law.ex_comm, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun M => ?_
    split_ifs with unit
    · rw [one_mul]
      exact ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 fun R R' e =>
        funext fun i => mulVec_injective_iff_isUnit.2 unit (congrFun e i))) ψ
    · simp
  have := (unif (Fin D → Fin d → F)).ex_le_const largest
  show _ ≤ θ R
  nlinarith [quarter_lt_pr_isUnit (K := F) (n := Fin d), (unif (Fin D → Fin d → F)).ex_nonneg ψ nonneg]

end MerklePuzzles
