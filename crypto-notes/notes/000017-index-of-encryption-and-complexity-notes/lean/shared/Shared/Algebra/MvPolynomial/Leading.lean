import Shared.Algebra.MvPolynomial.Basic

/-!
# Leading monomials

Each variable gets a weight in an ordered monoid, and a monomial leads a polynomial if it is heavier than all the others.
Dictionary order on exponents below `B` is the case of the weights `B ^ k`. Leading monomials multiply, and polynomials with
different leading monomials are linearly independent.
-/

noncomputable section

open Finset

variable {σ ι R M : Type*} [AddCommMonoid M]

namespace MvPolynomial

variable [LinearOrder M] [CommRing R] {w : σ → M} {p q : MvPolynomial σ R} {s t : σ →₀ ℕ}

/-- The monomial `s` occurs in `p`, and every other monomial of `p` is lighter. -/
structure IsLeadingMonomial (w : σ → M) (p : MvPolynomial σ R) (s : σ →₀ ℕ) : Prop where
  coeff_ne_zero : p.coeff s ≠ 0
  weight_lt : ∀ t ∈ p.support, t ≠ s → Finsupp.weight w t < Finsupp.weight w s

theorem isLeadingMonomial_monomial {a : R} (h : a ≠ 0) : IsLeadingMonomial w (monomial s a) s := by
  classical exact ⟨by simpa using h, fun t ht e => (e (mem_singleton.1 (support_monomial_subset ht))).elim⟩

theorem exists_isLeadingMonomial (hp : p ≠ 0) (hw : Set.InjOn (Finsupp.weight w) (p.support : Set (σ →₀ ℕ))) :
    ∃ s, IsLeadingMonomial w p s :=
  have ⟨s, hs, h⟩ := exists_max_image p.support (Finsupp.weight w) (support_nonempty.2 hp)
  ⟨s, mem_support_iff.1 hs, fun t ht e => (h t ht).lt_of_ne (mt (hw ht hs) e)⟩

/-- In a sum of terms, one that is heavier than all the others leads. -/
theorem isLeadingMonomial_sum_monomial {I : Finset ι} {s : ι → σ →₀ ℕ} {a : ι → R} {j : ι} (hj : j ∈ I) (ha : a j ≠ 0)
    (h : ∀ k ∈ I, k ≠ j → a k ≠ 0 → Finsupp.weight w (s k) < Finsupp.weight w (s j)) :
    IsLeadingMonomial w (∑ k ∈ I, monomial (s k) (a k)) (s j) := by
  classical
  refine ⟨?_, fun t ht e => ?_⟩
  · rw [coeff_sum, sum_eq_single_of_mem j hj fun k hk e => ?_]
    · simpa using ha
    · rw [coeff_monomial]; exact ite_eq_right_iff.2 fun hs => by_contra fun h0 => (h k hk e h0).ne (by rw [hs])
  · rw [mem_support_iff, coeff_sum] at ht
    obtain ⟨k, hk, hc⟩ := exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨rfl, h0⟩ : s k = t ∧ a k ≠ 0 := by simpa using hc
    exact h k hk (fun h => e (by rw [h])) h0

namespace IsLeadingMonomial

theorem ne_zero (h : IsLeadingMonomial w p s) : p ≠ 0 := ne_zero_iff.2 ⟨s, h.coeff_ne_zero⟩

theorem weight_le (h : IsLeadingMonomial w p s) (ht : t ∈ p.support) : Finsupp.weight w t ≤ Finsupp.weight w s :=
  (eq_or_ne t s).elim (fun e => e ▸ le_rfl) fun e => (h.weight_lt t ht e).le

/-- The weight of a leading monomial is the weighted degree of the polynomial. -/
theorem weightedTotalDegree'_eq (h : IsLeadingMonomial w p s) : weightedTotalDegree' w p = Finsupp.weight w s :=
  le_antisymm (Finset.sup_le fun _ ht => WithBot.coe_le_coe.2 (h.weight_le ht))
    (Finset.le_sup (f := fun t : σ →₀ ℕ => (Finsupp.weight w t : WithBot M)) (mem_support_iff.2 h.coeff_ne_zero))

theorem linearIndependent [IsDomain R] {p : ι → MvPolynomial σ R} {s : ι → σ →₀ ℕ}
    (h : ∀ j, IsLeadingMonomial w (p j) (s j)) (hs : Function.Injective s) : LinearIndependent R p := by
  classical
  refine linearIndependent_iff'.2 fun I c e k hk => by_contra fun h0 => ?_
  obtain ⟨j, hj, hmax⟩ := exists_max_image {j ∈ I | c j ≠ 0} (fun j => Finsupp.weight w (s j)) ⟨k, mem_filter.2 ⟨hk, h0⟩⟩
  replace e := congrArg (·.coeff (s j)) e
  simp only [coeff_sum, coeff_smul, smul_eq_mul] at e
  rw [sum_eq_single_of_mem j (mem_filter.1 hj).1 fun l hl ne => by_contra fun (h0 : c l * _ ≠ 0) =>
    ((h l).weight_lt _ (mem_support_iff.2 (right_ne_zero_of_mul h0)) (hs.ne ne.symm)).not_ge
      (hmax l (mem_filter.2 ⟨hl, left_ne_zero_of_mul h0⟩))] at e
  exact mul_ne_zero (mem_filter.1 hj).2 (h j).coeff_ne_zero e

variable [IsOrderedCancelAddMonoid M]

theorem weight_add_lt (hp : IsLeadingMonomial w p s) (hq : IsLeadingMonomial w q t) {a b : σ →₀ ℕ} (ha : a ∈ p.support)
    (hb : b ∈ q.support) (h : (a, b) ≠ (s, t)) : Finsupp.weight w (a + b) < Finsupp.weight w (s + t) := by
  rw [map_add, map_add]
  obtain rfl | e := eq_or_ne a s
  · exact add_lt_add_of_le_of_lt le_rfl (hq.weight_lt b hb fun e => h (by rw [e]))
  · exact add_lt_add_of_lt_of_le (hp.weight_lt a ha e) (hq.weight_le hb)

theorem coeff_mul (hp : IsLeadingMonomial w p s) (hq : IsLeadingMonomial w q t) :
    (p * q).coeff (s + t) = p.coeff s * q.coeff t := by
  classical
  rw [MvPolynomial.coeff_mul]
  exact sum_eq_single_of_mem (s, t) (mem_antidiagonal.2 rfl) fun x hx e => by_contra fun h0 =>
    (hp.weight_add_lt hq (mem_support_iff.2 (left_ne_zero_of_mul h0)) (mem_support_iff.2 (right_ne_zero_of_mul h0)) e).ne
      (by rw [mem_antidiagonal.1 hx])

variable [IsDomain R]

theorem mul (hp : IsLeadingMonomial w p s) (hq : IsLeadingMonomial w q t) : IsLeadingMonomial w (p * q) (s + t) := by
  refine ⟨hp.coeff_mul hq ▸ mul_ne_zero hp.coeff_ne_zero hq.coeff_ne_zero, fun u hu e => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_support_mul hu
  exact hp.weight_add_lt hq ha hb fun h => e (by cases h; rfl)

theorem prod {I : Finset ι} {p : ι → MvPolynomial σ R} {s : ι → σ →₀ ℕ} (h : ∀ j ∈ I, IsLeadingMonomial w (p j) (s j)) :
    IsLeadingMonomial w (∏ j ∈ I, p j) (∑ j ∈ I, s j) := by
  induction I using Finset.cons_induction with
  | empty => exact isLeadingMonomial_monomial (s := 0) one_ne_zero
  | cons j I hj ih => simpa using (h j (mem_cons_self ..)).mul (ih fun k hk => h k (mem_cons.2 (.inr hk)))

theorem pow (hp : IsLeadingMonomial w p s) (n : ℕ) : IsLeadingMonomial w (p ^ n) (n • s) := by
  simpa using prod (I := range n) fun _ _ => hp

end IsLeadingMonomial

end MvPolynomial
