import Vrf.Math.Rabin
import Vrf.Math.Ascon.Statement
/-! # The field F_2[X]/(X^320 + X^4 + X^3 + X + 1)

Bit `64i + j` of an element, the coefficient of `X^(64i + j)`, is bit `j` of lane `i` of an Ascon state. -/
namespace Vrf.Math
open Polynomial
set_option maxRecDepth 5000

noncomputable def f320 : (ZMod 2)[X] := X ^ 320 + X ^ 4 + X ^ 3 + X + 1
theorem poly_320 : poly m320 = f320 := by
  rw [m320_eq, poly_xor, poly_xor, poly_xor, poly_xor, poly_shiftLeft, poly_shiftLeft, poly_shiftLeft, poly_one, poly_two, f320]
  simp only [one_mul]
instance : Fact (Irreducible f320) := ⟨poly_320 ▸ irreducible_m320⟩
theorem f320_monic : f320.IsMonicOfDegree 320 := poly_320 ▸ log2_m320 ▸ poly_isMonicOfDegree m320_ne
attribute [irreducible] f320

abbrev F320 := AdjoinRoot f320
instance : CharP F320 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F320).injective 2
namespace F320
/-- The powers of X, by lane and bit. -/
noncomputable def basis : Module.Basis (Fin 5 × ZMod 64) (ZMod 2) F320 := (AdjoinRoot.powerBasis' f320_monic.monic).basis.reindex
  ((finCongr (show f320.natDegree = 5 * 64 from f320_monic.natDegree_eq)).trans (finProdFinEquiv : Fin 5 × Fin 64 ≃ _).symm :
    Fin f320.natDegree ≃ Fin 5 × Fin 64)
theorem basis_apply (i : Fin 5) (j : ZMod 64) : basis (i, j) = AdjoinRoot.root f320 ^ (64 * i.val + j.val) := by
  refine (Module.Basis.reindex_apply _ _ _).trans ((PowerBasis.basis_eq_pow _ _).trans ?_)
  exact congrArg (AdjoinRoot.root f320 ^ ·) (Nat.add_comm _ _)
/-- An element as an Ascon state. -/
noncomputable def lanes : F320 ≃ₗ[ZMod 2] Ascon.State (ZMod 2) := basis.equivFun.trans (LinearEquiv.curry (ZMod 2) _ _ _)
theorem lanes_symm (s : Ascon.State (ZMod 2)) :
    lanes.symm s = ∑ i, ∑ j, s i j • AdjoinRoot.root f320 ^ (64 * i.val + j.val) := by
  simp [lanes, Fintype.sum_prod_type, basis_apply]
noncomputable instance : Fintype F320 := .ofEquiv _ lanes.symm.toEquiv
theorem card : Fintype.card F320 = 2 ^ 320 := by
  rw [Fintype.card_congr basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
end F320
end Vrf.Math
