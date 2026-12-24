import Mathlib

/-! # Dimension as the trace of an orthogonal projection -/

noncomputable section

namespace OrDegree

open Finset Module RealInnerProductSpace
open EuclideanSpace (basisFun basisFun_inner inner_basisFun_real)

variable {α : Type} [Fintype α] {V : Submodule ℝ (EuclideanSpace ℝ α)} {u : EuclideanSpace ℝ α}

/-- The Cauchy–Schwarz inequality, for a vector in `V`. -/
theorem sq_inner_le_of_mem (hu : u ∈ V) (v : EuclideanSpace ℝ α) :
    ⟪u, v⟫ ^ 2 ≤ ‖V.starProjection v‖ ^ 2 * ‖u‖ ^ 2 := by
  have same : ⟪V.starProjection v, u⟫ = ⟪u, v⟫ := by
    rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.2 hu, real_inner_comm]
  simpa only [same, real_inner_self_eq_norm_sq, sq] using real_inner_mul_inner_self_le (V.starProjection v) u

variable (V) in
/-- The diagonal entry at `a` of the orthogonal projection onto `V`. -/
def projDiag (a : α) : ℝ := V.starProjection (basisFun α ℝ a) a

theorem projDiag_eq_norm_sq (a : α) : projDiag V a = ‖V.starProjection (basisFun α ℝ a)‖ ^ 2 := by
  rw [projDiag, ← inner_basisFun_real]
  exact V.re_inner_starProjection_eq_normSq _

theorem projDiag_nonneg (a : α) : 0 ≤ projDiag V a := (sq_nonneg _).trans_eq (projDiag_eq_norm_sq a).symm

theorem projDiag_orthogonal (a : α) : projDiag Vᗮ a = 1 - projDiag V a := by
  classical
  simp [projDiag]

/-- A vector of `V` has at most a fraction `projDiag V a` of its squared length on the coordinate `a`. -/
theorem sq_apply_le_of_mem (hu : u ∈ V) (a : α) : u a ^ 2 ≤ projDiag V a * ‖u‖ ^ 2 := by
  rw [projDiag_eq_norm_sq, ← inner_basisFun_real]
  exact sq_inner_le_of_mem hu _

variable (V)

theorem sum_projDiag : ∑ a, projDiag V a = finrank ℝ V := by
  have projection : LinearMap.IsProj V V.starProjection.toLinearMap :=
    ⟨V.starProjection_apply_mem, fun _ => V.starProjection_eq_self_iff.2⟩
  rw [← projection.trace, LinearMap.trace_eq_sum_inner _ (basisFun α ℝ)]
  simp only [basisFun_inner, projDiag, ContinuousLinearMap.coe_coe]

/-- **The trace bound.** If no vector of `V` has more than a fraction `K a` of its squared length on the coordinate `a`,
then `V` has dimension at most `∑ a, K a`. For the dimension is the trace of the projection onto `V`, whose diagonal
entries are at most `K a`. -/
theorem finrank_le_sum (K : α → ℝ) (nonneg : ∀ a, 0 ≤ K a) (h : ∀ u ∈ V, ∀ a, u a ^ 2 ≤ K a * ‖u‖ ^ 2) :
    finrank ℝ V ≤ ∑ a, K a := by
  rw [← sum_projDiag]
  gcongr with a
  have column := h _ (V.starProjection_apply_mem (basisFun α ℝ a)) a
  rw [← projDiag, ← projDiag_eq_norm_sq] at column
  nlinarith [nonneg a]

end OrDegree
