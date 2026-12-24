import Foundations.Bits.Basic
import Foundations.Math.Linear

/-! Dimension of a space of bit strings, and the description of linear maps on bit strings by columns. -/

noncomputable section

namespace Pke

open Module

variable {U W : Type} [AddCommGroup U] [Module F2 U] [Finite U] [AddCommGroup W] [Module F2 W]

theorem finrank_eq_len [Bits W] [LinearBits W] : finrank F2 W = len W := by
  rw [((bitsEquiv W).toLinearEquiv (ZMod.map_smul (bitsEquiv W))).finrank_eq, finrank_fintype_fun_eq_card, card_idx]

theorem finrank_le_inf_ker [Bits W] [LinearBits W] (R : Submodule F2 U) (A : U →ₗ[F2] W) :
    finrank F2 R ≤ finrank F2 (R ⊓ LinearMap.ker A : Submodule F2 U) + len W := by
  have : Finite W := Finite.of_injective _ (bitsEquiv W).injective
  rw [← finrank_inf_ker_add_finrank_map R A, ← finrank_eq_len]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

section Columns
variable {X Y : Type} [AddCommGroup X] [Module F2 X] [Bits X] [LinearBits X] [AddCommGroup Y] [Module F2 Y]

open Classical in
/-- The values of a linear map at the unit vectors. -/
noncomputable def columns (A : X →ₗ[F2] Y) (i : Idx X) : Y := A ((bitsEquiv X).symm (Pi.single i 1))

theorem apply_eq_sum_columns (A : X →ₗ[F2] Y) (x : X) : A x = ∑ i, bit i x • columns A i := by
  classical
  simp only [columns, ← map_smul, ← map_sum]
  refine congrArg A (Faithful.inj (funext fun j => ?_))
  simp [bits, bit_sum, bit_smul, bit_bitsEquiv_symm, Pi.single_apply]

/-- The linear map sending the unit vectors to prescribed values. -/
noncomputable def ofColumns (v : Idx X → Y) : X →ₗ[F2] Y where
  toFun x := ∑ i, bit i x • v i
  map_add' x y := by simp only [LinearBits.bit_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [bit_smul, mul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem columns_ofColumns (v : Idx X → Y) : columns (ofColumns v) = v := by
  classical
  funext i
  simp [columns, ofColumns, bit_bitsEquiv_symm, Pi.single_apply]

theorem columns_bijective : Function.Bijective (columns : (X →ₗ[F2] Y) → Idx X → Y) :=
  ⟨fun A B h => LinearMap.ext fun x => by rw [apply_eq_sum_columns, h, ← apply_eq_sum_columns],
    fun v => ⟨_, columns_ofColumns v⟩⟩

end Columns

end Pke
