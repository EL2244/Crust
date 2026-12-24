import Majority.Approximation.Weight
import Shared.LinearAlgebra.Definitions.Spectral

/-!
# The projection that reads the input

This is the paper's Π(z), from Step 3 of the proof of Theorem 3.2. It is built from blocks of size one or two.
-/

namespace Majority.Approximation
open Finset Matrix

variable {ι V W : Type} [Fintype V] [Fintype W]

/-- An orthogonal projection whose entries are affine functions of the input with non-negative coefficients. So the
weight of an entry is its value on the input of all ones. -/
structure Reader (ι V : Type) [Fintype V] where
  proj : (ι → Bool) → Matrix V V ℝ
  isProjection : ∀ z, IsStarProjection (proj z)
  entry : ∀ i j, HasPolynomial 1 (proj (fun _ => true) i j) fun z => proj z i j

namespace Reader

theorem isSymm (P : Reader ι V) (z : ι → Bool) : (P.proj z).IsSymm := (P.isProjection z).isSelfAdjoint

theorem idem (P : Reader ι V) (z : ι → Bool) (x : V → ℝ) : P.proj z *ᵥ P.proj z *ᵥ x = P.proj z *ᵥ x := by
  rw [mulVec_mulVec, (P.isProjection z).isIdempotentElem.eq]

/-- One coordinate, which is kept if the variable `i` is 1. -/
def bit (i : ι) : Reader ι Unit where
  proj z := of fun _ _ => if z i then 1 else 0
  isProjection z := .of_isHermitian rfl (by ext; cases z i <;> simp [mul_apply])
  entry _ _ := .bit i

/-- One coordinate, which is always kept. -/
def one : Reader ι Unit where
  proj _ := of fun _ _ => 1
  isProjection _ := .of_isHermitian rfl (by ext; simp [mul_apply])
  entry _ _ := .const_of_nonneg zero_le_one

theorem one_mulVec (z : ι → Bool) (x : Unit → ℝ) : one.proj z *ᵥ x = x := by funext j; simp [one, mulVec, dotProduct]

/-- The direct sum. -/
def sum (P : Reader ι V) (Q : Reader ι W) : Reader ι (V ⊕ W) where
  proj z := fromBlocks (P.proj z) 0 0 (Q.proj z)
  isProjection z := .of_isHermitian (isHermitian_iff_isSymm.2 ((P.isSymm z).fromBlocks rfl (Q.isSymm z))) (by
    simp [fromBlocks_multiply, (P.isProjection z).isIdempotentElem.eq, (Q.isProjection z).isIdempotentElem.eq])
  entry
    | .inl i, .inl j => P.entry i j
    | .inr i, .inr j => Q.entry i j
    | .inl _, .inr _ | .inr _, .inl _ => .const_of_nonneg le_rfl

theorem sum_mulVec (P : Reader ι V) (Q : Reader ι W) (z : ι → Bool) (x : V → ℝ) (y : W → ℝ) :
    (P.sum Q).proj z *ᵥ Sum.elim x y = Sum.elim (P.proj z *ᵥ x) (Q.proj z *ᵥ y) := by
  simp only [sum, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]

/-- The matrix `M`, and two more coordinates that are replaced by their mean. -/
noncomputable def linkMatrix (M : Matrix V V ℝ) : Matrix ((V ⊕ Unit) ⊕ Unit) ((V ⊕ Unit) ⊕ Unit) ℝ := of fun
  | .inl (.inl i), .inl (.inl j) => M i j
  | .inl (.inl _), _ | _, .inl (.inl _) => 0
  | _, _ => 1 / 2

theorem linkMatrix_mulVec (M : Matrix V V ℝ) (x : (V ⊕ Unit) ⊕ Unit → ℝ) :
    linkMatrix M *ᵥ x =
      let mean := fun _ => (x (.inl (.inr ())) + x (.inr ())) / 2
      Sum.elim (Sum.elim (M *ᵥ fun i => x (.inl (.inl i))) mean) mean := by
  funext i
  rcases i with (i | i) | i <;> simp [linkMatrix, mulVec, dotProduct, Fintype.sum_sum_type] <;> ring

/-- Two more coordinates, which are linked: the projection replaces both by their mean. -/
noncomputable def link (P : Reader ι V) : Reader ι ((V ⊕ Unit) ⊕ Unit) where
  proj z := linkMatrix (P.proj z)
  isProjection z := by
    refine .of_isHermitian (isHermitian_iff_isSymm.2 (.ext ?_)) (ext_iff_mulVec.2 fun x => ?_)
    · rintro ((i | i) | i) ((j | j) | j) <;> first | exact (P.isSymm z).apply i j | rfl
    · simp only [← mulVec_mulVec, linkMatrix_mulVec, Sum.elim_inl, Sum.elim_inr, add_halves, P.idem]
  entry i j := by
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      first | exact P.entry i j | exact .const_of_nonneg (c := 0) le_rfl | exact .const_of_nonneg (c := 1 / 2) (by norm_num)

end Reader
end Majority.Approximation
