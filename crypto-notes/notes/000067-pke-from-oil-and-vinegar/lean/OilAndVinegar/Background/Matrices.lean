import Shared.LinearAlgebra.Blocks
import Shared.LinearAlgebra.Rank

/-! # A sum of products is one product -/

noncomputable section
namespace OilAndVinegar
open Matrix

variable {F I R M C : Type}

/-- The matrices `A i`, next to each other. -/
def sideBySide (A : I → Matrix R M F) : Matrix R (I × M) F := of fun r c => A c.1 r c.2

/-- The matrices `B i`, on top of each other. -/
def stacked (B : I → Matrix M C F) : Matrix (I × M) C F := of fun r c => B r.1 r.2 c

@[simp] theorem sideBySide_apply (A : I → Matrix R M F) (r : R) (c : I × M) : sideBySide A r c = A c.1 r c.2 := rfl

@[simp] theorem stacked_apply (B : I → Matrix M C F) (r : I × M) (c : C) : stacked B r c = B r.1 r.2 c := rfl

theorem sideBySide_mul_stacked [Field F] [Fintype I] [Fintype M] (A : I → Matrix R M F) (B : I → Matrix M C F) :
    sideBySide A * stacked B = ∑ i, A i * B i := by
  ext r c
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

end OilAndVinegar
