import AndGates.Definitions
import Shared.Algebra.Fields.Subfields

/-!
# The order of an irreducible polynomial

The order of `f` is the multiplicative order of its root. The roots of `f(X ^ t)` are the `t`-th roots of the roots of `f`.
If `t` divides the order of `f`, then passing to a factor of `f(X ^ t)` multiplies the order by exactly `t`, and the degree
by a divisor of `t`.
-/

noncomputable section

namespace AndGates.Shoup

open Polynomial

variable {f p : 𝔽₂[X]} {n t : ℕ}

/-- The multiplicative order of `X` modulo `f`. -/
def order (f : 𝔽₂[X]) : ℕ := orderOf (AdjoinRoot.root f)

theorem order_dvd_iff : order f ∣ n ↔ f ∣ X ^ n - 1 := by
  rw [order, orderOf_dvd_iff_pow_eq_one, ← AdjoinRoot.mk_eq_mk, map_pow, AdjoinRoot.mk_X, map_one]

/-- The degree of `f` is the order of 2 modulo the order of `f`. -/
theorem natDegree_dvd_iff (hf : Irreducible f) (pos : 0 < order f) : f.natDegree ∣ n ↔ order f ∣ 2 ^ n - 1 := by
  have unit : IsUnit (AdjoinRoot.root f) := (IsPrimitiveRoot.orderOf _).isUnit pos.ne'
  rw [← FiniteField.dvd_X_pow_card_pow_sub_X_iff hf, ← AdjoinRoot.mk_eq_mk, map_pow, AdjoinRoot.mk_X, ZMod.card, order,
    orderOf_dvd_iff_pow_eq_one, ← unit.mul_left_inj (c := 1), one_mul, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]

theorem order_lt_two_pow (hf : Irreducible f) (pos : 0 < order f) : order f < 2 ^ f.natDegree := by
  have := Nat.one_lt_two_pow hf.natDegree_pos.ne'
  have := Nat.le_of_dvd (by omega) ((natDegree_dvd_iff hf pos).1 dvd_rfl)
  omega

theorem squarefree_of_odd (odd : Odd n) : Squarefree (X ^ n - 1 : 𝔽₂[X]) :=
  (X_pow_sub_one_separable_iff.2 (ZMod.natCast_ne_zero_iff_odd.2 odd)).squarefree

/-- Every odd number is an order. -/
theorem exists_order_eq (odd : Odd n) : ∃ f, Irreducible f ∧ order f = n := by
  have : NeZero (n : 𝔽₂) := ⟨ZMod.natCast_ne_zero_iff_odd.2 odd⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure 𝔽₂) n
  have same (k : ℕ) : order (minpoly 𝔽₂ ζ) ∣ k ↔ n ∣ k := by
    simp [order_dvd_iff, minpoly.dvd_iff, sub_eq_zero, hζ.pow_eq_one_iff_dvd]
  exact ⟨_, minpoly.irreducible (Algebra.IsIntegral.isIntegral ζ), Nat.dvd_antisymm ((same _).2 dvd_rfl) ((same _).1 dvd_rfl)⟩

/-! ## Taking roots -/

theorem squarefree_comp (odd : Odd (order f)) (ht : t ∣ order f) : Squarefree (f.comp (X ^ t)) := by
  refine (squarefree_of_odd ((odd.of_dvd_nat ht).mul odd)).squarefree_of_dvd ?_
  simpa [comp_eq_aeval, pow_mul] using _root_.map_dvd (aeval (X ^ t : 𝔽₂[X])) (order_dvd_iff.1 (dvd_refl (order f)))

theorem order_of_dvd_comp (hf : Irreducible f) (hp : Irreducible p) (dvd : p ∣ f.comp (X ^ t)) (ht : t ∣ order f) :
    order p = t * order f := by
  have subst (g : 𝔽₂[X]) : p ∣ aeval (X ^ t) g ↔ f ∣ g :=
    ⟨fun h => hf.dvd_iff_not_isCoprime.2 fun coprime =>
      hp.not_isUnit ((coprime.map (aeval (X ^ t : 𝔽₂[X])).toRingHom).isUnit_of_dvd' dvd h),
      fun h => dvd.trans (_root_.map_dvd (aeval (X ^ t : 𝔽₂[X])) h)⟩
  have key (k : ℕ) : order p ∣ t * k ↔ order f ∣ k := by
    rw [order_dvd_iff, order_dvd_iff, ← subst, map_sub, map_pow, map_one, aeval_X, pow_mul]
  obtain ⟨k, hk⟩ := ht.trans ((key (order p)).1 (dvd_mul_left ..))
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) (hk ▸ mul_dvd_mul_left t ((key k).1 hk.dvd))

theorem natDegree_of_order_eq (hf : Irreducible f) (hp : Irreducible p) (pos : 0 < order f) (ht : t ∣ order f)
    (eq : order p = t * order f) : f.natDegree ∣ p.natDegree ∧ p.natDegree ∣ f.natDegree * t := by
  have pos' : 0 < order p := eq ▸ Nat.mul_pos (Nat.pos_of_dvd_of_pos ht pos) pos
  refine ⟨(natDegree_dvd_iff hf pos).2 ((Dvd.intro_left t eq.symm).trans ((natDegree_dvd_iff hp pos').1 dvd_rfl)), ?_⟩
  have small := (natDegree_dvd_iff hf pos).1 dvd_rfl
  -- Each of the `t` terms of a geometric sum is 1 modulo `t`.
  rw [natDegree_dvd_iff hp pos', eq, pow_mul, ← geom_sum_mul_of_one_le Nat.one_le_two_pow]
  refine mul_dvd_mul ?_ small
  have one : (2 ^ f.natDegree : ZMod t) = 1 := by
    simpa [Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero] using (ZMod.natCast_eq_zero_iff ..).2 (ht.trans small)
  simp [← ZMod.natCast_eq_zero_iff, one]

end AndGates.Shoup
