import Shared.Cryptography.Noise.Elimination
import Shared.LinearAlgebra.RankNormalForm
import RandomShortening.Definitions

/-!
# The messages that agree with the hints

Let `R` be the matrix of the rows at the revealed positions. The hints fix the message up to the kernel of `R`. Both
reductions work in a basis of that kernel.
-/

noncomputable section

namespace RandomShortening.LPN

open Complexity Cryptography Matrix Module
open Cryptography.Noise (generalizedInverse mul_generalizedInverse_mul)

variable {b k k₀ : ℕ} {R : Matrix (Fin b) (Fin k₀) F2} {C : Matrix (Fin k₀) (Fin k) F2}

/-- The columns of `C` are a basis of the space orthogonal to the rows of `R`. -/
structure IsKernelBasis (R : Matrix (Fin b) (Fin k₀) F2) (C : Matrix (Fin k₀) (Fin k) F2) : Prop where
  independent : Function.Injective C.mulVec
  spans : ∀ x, R *ᵥ x = 0 ↔ ∃ z, C *ᵥ z = x

theorem exists_isKernelBasis (independent : LinearIndependent F2 R.row) (sizes : b + k = k₀) :
    ∃ C : Matrix (Fin k₀) (Fin k) F2, IsKernelBasis R C := by
  have dim := R.rank_add_finrank_ker
  rw [rank_eq_card_height_iff_linearIndependent.2 independent, Fintype.card_fin, Fintype.card_fin] at dim
  obtain ⟨c, hc, span⟩ := (LinearMap.ker R.mulVecLin).exists_linearIndependent_span_eq (d := k) (by omega)
  refine ⟨(of c)ᵀ, mulVec_injective_iff.2 hc, fun x => ?_⟩
  exact (SetLike.ext_iff.1 ((range_mulVecLin (of c)ᵀ).trans span) x).symm

/-- The projection onto the kernel that Gaussian elimination finds. -/
def projection (R : Matrix (Fin b) (Fin k₀) F2) : Matrix (Fin k₀) (Fin k₀) F2 := 1 - generalizedInverse R * R

theorem mul_projection (R : Matrix (Fin b) (Fin k₀) F2) : R * projection R = 0 := by
  rw [projection, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_generalizedInverse_mul, sub_self]

namespace IsKernelBasis

variable (h : IsKernelBasis R C)
include h

theorem kills (z : Str k) : R *ᵥ C *ᵥ z = 0 := (h.spans _).2 ⟨z, rfl⟩

theorem mul_unit {Q : Matrix (Fin k) (Fin k) F2} (unit : IsUnit Q) : IsKernelBasis R (C * Q) := by
  obtain ⟨Q, rfl⟩ := unit
  refine ⟨fun z z' same => ?_, fun x => (h.spans x).trans ⟨?_, ?_⟩⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec] at same
    exact mulVec_injective_of_isUnit Q.isUnit (h.independent same)
  · rintro ⟨z, rfl⟩
    exact ⟨Q⁻¹.val *ᵥ z, by rw [mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, mulVec_mulVec ..⟩

/-- Some matrix `D` reads off the coordinates of the projection of a vector. -/
theorem exists_coordinates : ∃ D : Matrix (Fin k) (Fin k₀) F2, C * D = projection R ∧ D * C = 1 := by
  choose d hd using fun j => (h.spans fun i => projection R i j).1 (funext fun i => congrFun₂ (mul_projection R) i j)
  have project : C * (of d)ᵀ = projection R := Matrix.ext fun i j => congrFun (hd j) i
  refine ⟨(of d)ᵀ, project, ext_iff_mulVec.2 fun z => h.independent ?_⟩
  rw [mulVec_mulVec, ← Matrix.mul_assoc, project, ← mulVec_mulVec, projection, sub_mulVec, ← mulVec_mulVec, h.kills]
  simp

end IsKernelBasis

end RandomShortening.LPN
