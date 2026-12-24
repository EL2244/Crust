import Shared.Complexity.Bits.Basic

/-! The dimension of a space of bit strings. Its basis of unit vectors is `Basis.ofEquivFun (bitsLinearEquiv W)`. -/

noncomputable section

namespace Complexity

open Module

variable {W : Type} [AddCommGroup W] [Module F2 W] [Bits W] [LinearBits W]

/-- The coordinates of a space of bit strings, as a linear map. -/
def bitsLinearEquiv (W : Type) [AddCommGroup W] [Module F2 W] [Bits W] [LinearBits W] : W ≃ₗ[F2] (Idx W → F2) :=
  { bitsEquiv W with map_smul' := fun c x => funext fun j => bit_smul j c x }

theorem finrank_eq_len : finrank F2 W = len W := by
  rw [(bitsLinearEquiv W).finrank_eq, finrank_fintype_fun_eq_card, card_idx]

end Complexity
