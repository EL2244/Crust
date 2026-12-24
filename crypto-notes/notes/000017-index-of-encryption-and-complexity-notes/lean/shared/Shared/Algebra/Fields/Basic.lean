import Shared.Algebra.Polynomial.Roots

/-! Primitive elements and sums of powers in a finite field, and the powers of the Frobenius map. -/

noncomputable section

open Finset Polynomial

namespace FiniteField

variable (K : Type*) [Field K] [Fintype K]

/-- A finite field has a primitive element: one whose powers are all the nonzero elements. -/
theorem exists_generator : ∃ g : K, IsPrimitiveRoot g (Fintype.card K - 1) ∧
    ∀ a : K, a ≠ 0 → ∃ k < Fintype.card K - 1, g ^ k = a := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card] at hg
  have h : IsPrimitiveRoot (g : K) (Fintype.card K - 1) := IsPrimitiveRoot.coe_units_iff.2 (hg ▸ .orderOf g)
  have : NeZero (Fintype.card K - 1) := ⟨(Nat.sub_pos_of_lt Fintype.one_lt_card).ne'⟩
  exact ⟨g, h, fun a ha => h.eq_pow_of_pow_eq_one (pow_card_sub_one_eq_one a ha)⟩

theorem exists_isPrimitiveRoot {n : ℕ} (h : n ∣ Fintype.card K - 1) : ∃ ω : K, IsPrimitiveRoot ω n := by
  obtain ⟨g, hg, -⟩ := exists_generator K
  obtain ⟨m, hm⟩ := h
  exact ⟨g ^ m, hg.pow (Nat.sub_pos_of_lt Fintype.one_lt_card) (hm.trans (mul_comm _ _))⟩

/-- The sum of the `i`-th powers of all elements. -/
theorem sum_pow (i : ℕ) : ∑ x : K, x ^ i = if i ≠ 0 ∧ Fintype.card K - 1 ∣ i then -1 else 0 := by
  classical
  by_cases h0 : i = 0
  · simp [h0, cast_card_eq_zero]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h.2
    rw [← sum_erase univ (f := fun x : K => x ^ _) (zero_pow h0), sum_congr rfl fun (x : K) hx =>
      (by rw [pow_mul, pow_card_sub_one_eq_one x (ne_of_mem_erase hx), one_pow] : x ^ ((Fintype.card K - 1) * k) = 1),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_one, Nat.cast_sub Fintype.card_pos, cast_card_eq_zero]
    simp
  obtain ⟨g, hg, -⟩ := exists_generator K
  have hg0 : g ≠ 0 := hg.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have : ∑ x : K, (g * x) ^ i = ∑ x : K, x ^ i :=
    (Finite.injective_iff_bijective.1 (mul_right_injective₀ hg0)).sum_comp (· ^ i)
  simp only [mul_pow, ← mul_sum] at this
  by_contra hs
  exact h ⟨h0, (hg.pow_eq_one_iff_dvd i).1 (mul_right_cancel₀ hs (this.trans (one_mul _).symm))⟩

/-! ### The polynomial `X ^ q - X` -/

section
variable (L : Type*) [Field L] {q : ℕ}

theorem X_pow_card_sub_X_monic (hq : 1 < q) : (X ^ q - X : L[X]).Monic :=
  monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)

end

theorem prod_X_sub_C : ∏ a : K, (X - C a) = X ^ Fintype.card K - X :=
  (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (X_pow_card_sub_X_monic K Fintype.one_lt_card)
    (prod_X_sub_C_dvd_of_eval_eq_zero fun a _ => by simp [pow_card])
    (by rw [X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card, natDegree_finsetProd_X_sub_C_eq_card, card_univ])).symm

/-! ### The Frobenius map -/

variable (R : Type*) [CommRing R] [Algebra K R]

theorem frobeniusAlgHom_pow_apply (n : ℕ) (x : R) : (frobeniusAlgHom K R ^ n) x = x ^ Fintype.card K ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one, AlgHom.one_apply]
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, frobeniusAlgHom_apply, pow_succ, pow_mul]

variable {R}

theorem add_pow_card_pow (x y : R) (n : ℕ) :
    (x + y) ^ Fintype.card K ^ n = x ^ Fintype.card K ^ n + y ^ Fintype.card K ^ n := by
  simp only [← frobeniusAlgHom_pow_apply, map_add]

theorem sub_pow_card_pow (x y : R) (n : ℕ) :
    (x - y) ^ Fintype.card K ^ n = x ^ Fintype.card K ^ n - y ^ Fintype.card K ^ n := by
  simp only [← frobeniusAlgHom_pow_apply, map_sub]

theorem sum_pow_card_pow {ι : Type*} (s : Finset ι) (x : ι → R) (n : ℕ) :
    (∑ i ∈ s, x i) ^ Fintype.card K ^ n = ∑ i ∈ s, x i ^ Fintype.card K ^ n := by
  simp only [← frobeniusAlgHom_pow_apply, map_sum]

variable {K}

theorem aeval_pow_card_pow (f : K[X]) (x : R) (n : ℕ) : aeval (x ^ Fintype.card K ^ n) f = aeval x f ^ Fintype.card K ^ n := by
  simp only [← frobeniusAlgHom_pow_apply, aeval_algHom_apply]

/-- In an extension field, the Frobenius map fixes exactly the base field. -/
theorem pow_card_eq_self_iff {L : Type*} [Field L] [Algebra K L] {x : L} :
    x ^ Fintype.card K = x ↔ ∃ a : K, algebraMap K L a = x := by
  have h := congrArg (aeval x) (prod_X_sub_C K)
  simp only [map_prod, map_sub, map_pow, aeval_X, aeval_C] at h
  rw [← sub_eq_zero, ← h, prod_eq_zero_iff]
  simp only [mem_univ, true_and, sub_eq_zero, eq_comm (a := x)]

end FiniteField
