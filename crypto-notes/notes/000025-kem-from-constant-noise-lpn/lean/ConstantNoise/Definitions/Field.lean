import ConstantNoise.Definitions.Strings

/-! # The field of 2^10 elements, and the Reed–Solomon code -/

noncomputable section
namespace ConstantNoise
open Polynomial

def fieldModulus : F2[X] := X ^ 10 + X ^ 3 + 1

theorem fieldModulus_monic : fieldModulus.Monic := by unfold fieldModulus; monicity!

theorem fieldModulus_natDegree : fieldModulus.natDegree = 10 := by unfold fieldModulus; compute_degree!

/-- A root x of a factor of degree d ≤ 5 would satisfy x^(2^d) = x, which contradicts x^10 + x^3 + 1 = 0. -/
instance : Fact (Irreducible fieldModulus) := by
  refine ⟨(fieldModulus_monic.irreducible_iff_lt_natDegree_lt fun h => ?_).2 fun q monic low dvd => ?_⟩
  · simpa [h] using fieldModulus_natDegree
  rw [fieldModulus_natDegree, Finset.mem_Ioc] at low
  obtain ⟨g, irreducible, factor⟩ := exists_irreducible_of_natDegree_pos low.1
  have := Fact.mk irreducible
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_algebraMap' F2 2
  have root := AdjoinRoot.mk_eq_zero.2 (factor.trans dvd)
  have fixed := AdjoinRoot.mk_eq_zero.2 (irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl)
  simp only [fieldModulus, map_add, map_sub, map_pow, map_one, AdjoinRoot.mk_X, Nat.card_zmod] at root fixed
  have pos := irreducible.natDegree_pos
  have le : g.natDegree ≤ 5 := (natDegree_le_of_dvd factor monic.ne_zero).trans low.2
  interval_cases g.natDegree <;> grind

/-- The field F₂[X] / (X^10 + X^3 + 1). -/
abbrev F1024 : Type := AdjoinRoot fieldModulus

theorem element_bijective : Function.Bijective fun a : Str 10 => ∑ i, a i • AdjoinRoot.root fieldModulus ^ i.val := by
  let basis := (AdjoinRoot.powerBasis' fieldModulus_monic).basis.reindex (finCongr fieldModulus_natDegree)
  have powers (i) : basis i = AdjoinRoot.root fieldModulus ^ i.val :=
    (Module.Basis.reindex_apply ..).trans (PowerBasis.basis_eq_pow ..)
  convert basis.equivFun.symm.bijective
  simp [powers]

/-- Ten bits stand for the element whose coefficient of X^i is bit `i`. -/
def element : Str 10 ≃ F1024 := .ofBijective (fun a => ∑ i, a i • AdjoinRoot.root fieldModulus ^ i.val) element_bijective

/-- φ(g), for the polynomial φ of degree at most 2 that has the given values at 0, 1 and 2. -/
@[irreducible] def reedSolomon (values : Fin 3 → Str 10) (g : Fin 6) : Str 10 :=
  let φ := Lagrange.interpolate .univ (fun i : Fin 3 => element (bin 10 i)) fun i => element (values i)
  element.symm (φ.eval (element (bin 10 g)))

end ConstantNoise
