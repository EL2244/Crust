import Mathlib

/-! # Two states side by side

The state of two registers is the tensor product of their states, and their numbers of qubits add. -/

noncomputable section

namespace ThreeQueryLCC

open Matrix Finset
open Fintype (card)
open scoped Kronecker

variable {U U' : Type} [Fintype U] [Fintype U']

/-- The tensor product of two vectors. -/
def tensor (u : U → ℝ) (u' : U' → ℝ) : U × U' → ℝ := fun k => u k.1 * u' k.2

theorem tensor_dotProduct (u v : U → ℝ) (u' v' : U' → ℝ) : tensor u u' ⬝ᵥ tensor v v' = (u ⬝ᵥ v) * (u' ⬝ᵥ v') := by
  simp only [dotProduct, tensor, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem kronecker_mulVec_tensor (A : Matrix U U ℝ) (A' : Matrix U' U' ℝ) (u : U → ℝ) (u' : U' → ℝ) :
    (A ⊗ₖ A') *ᵥ tensor u u' = tensor (A *ᵥ u) (A' *ᵥ u') :=
  funext fun k => tensor_dotProduct (A k.1) u (A' k.2) u'

omit [Fintype U] [Fintype U'] in
theorem isSymm_kronecker {A : Matrix U U ℝ} {A' : Matrix U' U' ℝ} (h : A.IsSymm) (h' : A'.IsSymm) : (A ⊗ₖ A').IsSymm :=
  .ext fun i j => congrArg₂ (· * ·) (h.apply i.1 j.1) (h'.apply i.2 j.2)

theorem log_card_prod_le {L L' : ℝ} (h : Real.log (card U) ≤ L) (h' : Real.log (card U') ≤ L') :
    Real.log (card (U × U')) ≤ L + L' := by
  refine le_trans ?_ (add_le_add h h')
  rw [Fintype.card_prod, Nat.cast_mul]
  by_cases zero : (card U : ℝ) * card U' = 0
  · rw [zero, Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · exact (Real.log_mul (left_ne_zero_of_mul zero) (right_ne_zero_of_mul zero)).le

end ThreeQueryLCC
