import PermutedCodes.FunctionField.Genus

/-!
# Finite extensions of function fields

A finite extension `F'` of a function field `F` is a function field. Every place of `F'` lies over a place of `F`, every
place of `F` has one over it, and a function of `F` has `[F' : F]` times as many poles in `F'` (Stichtenoth, Section
3.1).
-/

noncomputable section

namespace PermutedCodes

open Finset Module
open scoped IntermediateField

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']

/-- `P'` lies over `P`, with ramification index `e`. -/
structure Place.Over (P' : Place K F') (P : Place K F) (e : ℤ) : Prop where
  pos : 0 < e
  ord_eq : ∀ f, P'.ord (algebraMap F F' f) = e * P.ord f

variable [IsScalarTower K F F'] [FiniteDimensional F F']
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]

variable (K F F') in
include F in
theorem functionField_extension : ∃ _ : Algebra (RatFunc K) F', IsScalarTower K (RatFunc K) F' ∧ FunctionField K F' := by
  let _ : Algebra (RatFunc K) F' := ((algebraMap F F').comp (algebraMap (RatFunc K) F)).toAlgebra
  have : IsScalarTower (RatFunc K) F F' := .of_algebraMap_eq' rfl
  exact ⟨_, .to₁₂₄ K (RatFunc K) F F', .trans (RatFunc K) F F'⟩

variable (F) in
/-- The functions of `F` without a pole at `P'` form a valuation ring, which is the ring of a place below. -/
theorem Place.exists_below (P' : Place K F') : ∃ (P : Place K F) (e : ℤ), P'.Over P e := by
  let O := P'.ring.comap (algebraMap F F')
  have mem {f} : f ∈ O ↔ 0 ≤ P'.ord (algebraMap F F' f) := P'.mem_ring
  -- If nothing in `F` had a pole at `P'`, then a basis of `F'` would bound the orders of all poles there.
  obtain ⟨x, proper⟩ : ∃ x, x ∉ O := by
    by_contra! all
    let b := finBasis F F'
    let n := univ.sup fun j => (P'.ord (b j)).natAbs
    obtain ⟨t, t0, ht⟩ := P'.exists_ord_eq (-n - 1)
    have : t ∈ P'.atLeast (0 + -n) := b.sum_repr t ▸ sum_mem fun j hj => by
      have : _ ≤ n := le_sup (f := fun j => (P'.ord (b j)).natAbs) hj
      rw [Algebra.smul_def]
      exact mul_mem (all _) (P'.mem_of_le_ord (by omega))
    have := le_ord this t0
    omega
  obtain ⟨P, hP⟩ := exists_place_ring_eq O (fun a : K => by rw [mem, ← IsScalarTower.algebraMap_apply, ord_const]) proper
  obtain ⟨e, nonneg, he⟩ := P.exists_ratio P' (algebraMap F F') fun f hf => mem.1 (hP ▸ P.mem_ring.2 hf)
  exact ⟨P, e, nonneg.lt_of_ne (by rintro rfl; simp [mem, he] at proper), he⟩

variable (F') in
/-- Some function has its only pole at `P`. It has a pole in `F'` too, and that lies over `P`. -/
theorem Place.exists_above (P : Place K F) : ∃ (P' : Place K F') (e : ℤ), P'.Over P e := by
  obtain ⟨_, _, _⟩ := functionField_extension K F F'
  obtain ⟨d, hd⟩ := exists_one_more_pole K F
  obtain ⟨f, only, pole⟩ := hd (Finsupp.single P d.toNat)
    (deg_single P _ ▸ (Int.self_le_toNat d).trans (le_mul_of_one_le_right (by omega) (Int.natCast_pos.2 P.degree_pos))) P
  obtain ⟨f0, pole⟩ := Classical.not_imp.1 (mt P.mem_atLeast.2 pole)
  rw [Finsupp.single_eq_same] at pole
  obtain ⟨P', pole'⟩ :=
    exists_pole ((transcendental_algebraMap_iff (algebraMap F F').injective).2 (P.transcendental (f := f) (by omega)))
  obtain ⟨Q, e, above⟩ := P'.exists_below F
  obtain rfl : P = Q := by
    by_contra ne
    exact (above.ord_eq f ▸ pole').not_ge <|
      mul_nonneg above.pos.le (by simpa [ne] using le_ord (mem_riemannRoch.1 only Q) f0)
  exact ⟨P', e, above⟩

/-- The number of poles is multiplied by the degree of the extension. -/
theorem deg_poles_algebraMap [Algebra (RatFunc K) F'] [IsScalarTower K (RatFunc K) F'] [FunctionField K F'] (f : F) :
    deg (poles K (algebraMap F F' f)) = finrank F F' * deg (poles K f) := by
  by_cases hf : IsAlgebraic K f
  · simp [poles_eq_zero hf, poles_eq_zero (hf.algebraMap (A := F'))]
  let e : K⟮f⟯ ≃ₐ[K] K⟮algebraMap F F' f⟯ := (K⟮f⟯.equivMap (IsScalarTower.toAlgHom K F F')).trans <|
    IntermediateField.equivOfEq (by simp [IntermediateField.adjoin_map])
  rw [deg_poles_eq_finrank hf, deg_poles_eq_finrank ((transcendental_algebraMap_iff (algebraMap F F').injective).2 hf),
    ← Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (.refl F') rfl, ← finrank_mul_finrank K⟮f⟯ F F',
    Nat.cast_mul, mul_comm]

end PermutedCodes
