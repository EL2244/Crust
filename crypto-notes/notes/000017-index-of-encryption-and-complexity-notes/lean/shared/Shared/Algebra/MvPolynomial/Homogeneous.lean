import Shared.Algebra.MvPolynomial.Basic

/-! Supplements to Mathlib's rules for homogeneous polynomials and homogeneous components. -/

noncomputable section

open Finset

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] {p q : MvPolynomial σ R} {m n : ℕ}

theorem mem_restrictSupport {A : Set (σ →₀ ℕ)} : p ∈ restrictSupport R A ↔ ∀ s ∈ p.support, s ∈ A := Iff.rfl

@[simp] theorem mem_restrictDegree_iff_degreeOf : p ∈ restrictDegree σ R n ↔ ∀ i, degreeOf i p ≤ n :=
  mem_restrictSupport.trans ⟨fun h i => degreeOf_le_iff.2 fun s hs => h s hs i, fun h s hs i => degreeOf_le_iff.1 (h i) s hs⟩

theorem isHomogeneous_iff : p.IsHomogeneous n ↔ ∀ s ∈ p.support, (s.sum fun _ e => e) = n := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported]; exact Iff.rfl

namespace IsHomogeneous

theorem smul (hp : p.IsHomogeneous n) (a : R) : IsHomogeneous (a • p) n := (homogeneousSubmodule σ R n).smul_mem a hp

theorem bind₁ (hp : p.IsHomogeneous m) {q : σ → MvPolynomial τ R} (hq : ∀ i, (q i).IsHomogeneous n) :
    (bind₁ q p).IsHomogeneous (n * m) := hp.aeval q hq

theorem eval₂_smul (hp : p.IsHomogeneous n) (f : R →+* S) (t : S) (x : σ → S) :
    p.eval₂ f (t • x) = t ^ n * p.eval₂ f x := by
  rw [eval₂_eq, eval₂_eq, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [mul_left_comm, ← isHomogeneous_iff.1 hp s hs, Finsupp.sum]

theorem eval_smul (hp : p.IsHomogeneous n) (t : R) (x : σ → R) : eval (t • x) p = t ^ n * eval x p := hp.eval₂_smul _ t x

end IsHomogeneous

theorem homogeneousComponent_totalDegree_ne_zero (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 :=
  have ⟨s, hs, e⟩ := exists_mem_support_eq_totalDegree hp
  ne_zero_iff.2 ⟨s, by rwa [coeff_homogeneousComponent, s.degree_eq_sum_id, ite_eq_left e, ← mem_support_iff]⟩

theorem sum_homogeneousComponent_of_le (h : p.totalDegree ≤ n) : ∑ k ∈ range (n + 1), homogeneousComponent k p = p :=
  (sum_subset (range_subset_range.2 (Nat.succ_le_succ h)) fun k _ hk =>
    homogeneousComponent_eq_zero k p (by simpa using hk)).symm.trans (sum_homogeneousComponent p)

theorem homogeneousComponent_mul (n : ℕ) (p q : MvPolynomial σ R) : homogeneousComponent n (p * q) =
    ∑ x ∈ antidiagonal n, homogeneousComponent x.1 p * homogeneousComponent x.2 q := by
  classical
  ext s
  simp only [coeff_sum, coeff_homogeneousComponent, coeff_mul]
  rw [sum_comm, sum_congr rfl (g := fun y => if s.degree = n then p.coeff y.1 * q.coeff y.2 else 0)
    (f := fun _ => ∑ _ ∈ _, _) fun y hy => ?_]
  · split_ifs <;> simp
  · rw [← mem_antidiagonal.1 hy, map_add]
    refine (sum_congr rfl fun x _ => ?_).trans <|
      (sum_ite_eq (antidiagonal n) (y.1.degree, y.2.degree) fun _ => p.coeff y.1 * q.coeff y.2).trans
        (by simp only [HasAntidiagonal.mem_antidiagonal])
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all

end MvPolynomial
