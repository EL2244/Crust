import BeyondAlekhnovich.Conventions.Rank
import BeyondAlekhnovich.Definitions
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.RandomLinear

/-!
# Random combinations of the columns of `L` survive noise of low rank

Let `Z` be a wide matrix of low rank, and let `X'` be uniform. Then the columns of `L X' + Z` almost surely span those
of `L`. This is the linear algebra behind absorbing (Lemma 12.2).
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {α β K W : Type} [Fintype K]

/-- The matrix product `L Q`. -/
def leftMul : (α → K → F2) →ₗ[F2] (K → β → F2) →ₗ[F2] α → β → F2 := mulLinearMap F2

theorem leftMul_apply (L : α → K → F2) (Q : K → β → F2) (a : α) (b : β) : leftMul L Q a b = ∑ k, L a k * Q k b := rfl

variable (K) in
theorem RankLE.exists_leftMul [Fintype β] {M : α → β → F2} {r : ℝ} (h : RankLE M r) (le : ⌊r⌋₊ ≤ Fintype.card K) :
    ∃ (L : α → K → F2) (Q : K → β → F2), M = leftMul L Q :=
  let ⟨L, Q, h⟩ := h.exists_factors K le
  ⟨L, Q, funext₂ h⟩

variable [Fintype α]

/-- `y (L Q) = (y L) Q` for a row vector `y`. -/
theorem combine_leftMul (L : α → K → F2) (Q : K → β → F2) (y : α → F2) :
    combine (leftMul L Q) y = combine Q (combine L y) := by
  funext b
  simp only [combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, leftMul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- If every relation among the rows of `L` holds among the rows of `M`, then `M` is a multiple of `L`. -/
theorem exists_leftMul_eq {L : α → K → F2} {M : α → β → F2} (h : ∀ y, combine L y = 0 → combine M y = 0) :
    ∃ Q, leftMul L Q = M := by
  choose Q hQ using fun b => ((Matrix.of L).exists_mulVec_eq_iff (M · b)).2 fun y relation => by
    simpa [combine, dotProduct] using congrFun (h y ((Matrix.vecMul_eq_sum ..).symm.trans relation)) b
  exact ⟨fun k b => Q b k, funext₂ fun a b => congrFun (hQ b) a⟩

/-- `L Q` is a multiple of `L X' + D X` unless a non-zero combination of the rows of `X'` lies in the row space of
`X`. -/
theorem pr_not_covered [Fintype W] (L D : α → K → F2) (X : K → W → F2) (Q : K → β → F2) :
    ((unif (K → W → F2)).pr fun X' => ¬∃ Q', leftMul (leftMul L X' + leftMul D X) Q' = leftMul L Q) ≤
      2 ^ Fintype.card K * 2 ^ Fintype.card K * (1 / 2 ^ Fintype.card W) := by
  classical
  have one (p : (K → F2) × (K → F2)) :
      ((unif (K → W → F2)).pr fun X' => p.1 ≠ 0 ∧ combine X' p.1 = -combine X p.2) ≤ 1 / 2 ^ Fintype.card W := by
    by_cases h : p.1 = 0
    · exact (Law.pr_eq_zero _ fun _ e => e.1 h).le.trans (by positivity)
    · exact (Law.pr_mono _ fun _ => And.right).trans
        ((pr_eq_of_unif (law_sum_smul (V := W → F2) h) (-combine X p.2)).le.trans (by simp))
  refine (Law.pr_mono _ fun X' fails => ?_).trans ((Law.pr_exists_le_card_mul_const _ one).trans (by simp))
  by_contra independent
  refine fails (exists_leftMul_eq fun y hy => ?_)
  have relation : combine X' (combine L y) + combine X (combine D y) = 0 := by
    rw [← combine_leftMul, ← combine_leftMul, ← hy]
    simp only [combine, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have : combine L y = 0 :=
    by_contra fun h => independent ⟨(combine L y, combine D y), h, eq_neg_of_add_eq_zero_left relation⟩
  rw [combine_leftMul, this]
  simp [combine]

end BeyondAlekhnovich
