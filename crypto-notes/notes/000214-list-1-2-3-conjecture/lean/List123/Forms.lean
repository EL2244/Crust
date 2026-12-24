import List123.Definitions

/-! # First facts about the forms and their monomials -/

open Finset MvPolynomial

namespace List123

variable {K ι σ : Type*} [Field K]

/-- If a polynomial has a monomial dividing `y ^ c`, then so does each of its divisors. -/
theorem HasMonomialDividing.of_dvd {p q : MvPolynomial σ K} {c : σ → ℕ} (h : HasMonomialDividing q c) (hpq : p ∣ q) :
    HasMonomialDividing p c := by
  classical
  obtain ⟨r, rfl⟩ := hpq
  obtain ⟨d, hd, hc⟩ := h
  obtain ⟨s, hs, t, -, rfl⟩ := mem_add.1 (support_mul p r (mem_support_iff.2 hd))
  exact ⟨s, mem_support_iff.1 hs, fun i => (Nat.le_add_right _ (t i)).trans (hc i)⟩

variable [Fintype σ]

@[simp] theorem mem_occurring {A : Matrix ι σ K} {J : Finset ι} {i : σ} : i ∈ occurring A J ↔ ∃ j ∈ J, A j i ≠ 0 := by
  simp [occurring]

theorem rowForm_eq_sum (A : Matrix ι σ K) (j : ι) : rowForm A j = ∑ i, A j i • X i := by
  simp only [Matrix.toMvPolynomial, smul_eq_C_mul, C_mul_X_eq_monomial]

@[simp] theorem eval_rowForm (A : Matrix ι σ K) (j : ι) (y : σ → K) : eval y (rowForm A j) = A j ⬝ᵥ y :=
  A.toMvPolynomial_eval_eq_apply j y

end List123
