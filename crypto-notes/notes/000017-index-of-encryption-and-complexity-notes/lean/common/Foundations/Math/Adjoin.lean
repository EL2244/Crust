import Mathlib
import Foundations.Math.F2

/-! Adjoining a root of a monic polynomial specified by its lower coefficients, and the resulting algebra. -/

noncomputable section

namespace Pke

open Polynomial

variable {A : Type} [CommRing A] {n : ℕ}

/-- The monic polynomial of degree `n` whose coefficients below the leading one are `c`. -/
noncomputable def monicOf (c : Fin n → A) : A[X] := X ^ n + ∑ i, C (c i) * X ^ (i : ℕ)

theorem monic_monicOf (c : Fin n → A) : (monicOf c).Monic := monic_X_pow_add (degree_sum_fin_lt c)

theorem natDegree_monicOf [Nontrivial A] (c : Fin n → A) : (monicOf c).natDegree = n :=
  (natDegree_add_eq_left_of_degree_lt ((degree_sum_fin_lt c).trans_eq (degree_X_pow n).symm)).trans (natDegree_X_pow n)

theorem monicOf_coeff {p : A[X]} (hp : p.Monic) : (monicOf fun i : Fin p.natDegree => p.coeff i) = p := by
  rw [monicOf, Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i), ← hp.as_sum]

/-- The basis formed by the powers of the adjoined root. -/
noncomputable def rootBasis [Nontrivial A] (c : Fin n → A) : Module.Basis (Fin n) A (AdjoinRoot (monicOf c)) :=
  (AdjoinRoot.powerBasis' (monic_monicOf c)).basis.reindex (finCongr (natDegree_monicOf c))

theorem rootBasis_apply [Nontrivial A] (c : Fin n → A) (i : Fin n) :
    rootBasis c i = AdjoinRoot.root (monicOf c) ^ (i : ℕ) := by
  rw [rootBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- The equation satisfied by the adjoined root. -/
theorem root_pow_eq (c : Fin n → A) :
    AdjoinRoot.root (monicOf c) ^ n = ∑ i, -c i • AdjoinRoot.root (monicOf c) ^ (i : ℕ) := by
  have h := AdjoinRoot.eval₂_root (monicOf c)
  conv_lhs at h => enter [3]; rw [monicOf]
  simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C] at h
  simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_neg, neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h

instance [Nontrivial A] [Finite A] (c : Fin n → A) : Finite (AdjoinRoot (monicOf c)) :=
  .of_injective _ (rootBasis c).equivFun.injective

theorem card_adjoinRoot [Nontrivial A] (c : Fin n → A) : Nat.card (AdjoinRoot (monicOf c)) = Nat.card A ^ n := by
  rw [Nat.card_congr (rootBasis c).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

/-- Irreducibility criterion: the polynomial is irreducible exactly when the quotient has no zero divisors. -/
theorem irreducible_monicOf_iff {F : Type} [Field F] (hn : 0 < n) (c : Fin n → F) :
    Irreducible (monicOf c) ↔ ∀ x y : AdjoinRoot (monicOf c), x * y = 0 → x = 0 ∨ y = 0 := by
  refine ⟨fun h x y => ?_, fun h => ?_⟩
  · have := Fact.mk h
    exact mul_eq_zero.1
  · refine Prime.irreducible
      ⟨(monic_monicOf c).ne_zero, not_isUnit_of_natDegree_pos _ (by rwa [natDegree_monicOf]), fun a b => ?_⟩
    simpa only [← AdjoinRoot.mk_eq_zero, map_mul] using h (AdjoinRoot.mk _ a) (AdjoinRoot.mk _ b)

/-- Each positive degree is the degree of some irreducible polynomial over the field with two elements. -/
theorem exists_irreducible_monicOf (hn : 0 < n) : ∃ c : Fin n → F2, Irreducible (monicOf c) := by
  obtain ⟨p, monic, irr, rfl⟩ : ∃ p : F2[X], p.Monic ∧ Irreducible p ∧ p.natDegree = n := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F2 (GaloisField 2 n)
    have int : IsIntegral F2 α := .of_finite F2 α
    exact ⟨minpoly F2 α, minpoly.monic int, minpoly.irreducible int,
      ((Field.primitive_element_iff_minpoly_natDegree_eq F2 α).1 hα).trans (GaloisField.finrank 2 hn.ne')⟩
  exact ⟨_, (monicOf_coeff monic).symm ▸ irr⟩

end Pke
