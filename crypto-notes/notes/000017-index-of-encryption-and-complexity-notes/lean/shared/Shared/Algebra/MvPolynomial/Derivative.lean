import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Algebra.MvPolynomial.Lines

/-! Formal partial derivatives: the rule for long products, their order and degree, and the chain rule. -/

noncomputable section

open Finset

namespace MvPolynomial

variable {σ τ ι R S : Type*} [CommSemiring R] [CommSemiring S] {p q : MvPolynomial σ R} {s : σ →₀ ℕ} {a : R} {i j : σ}
  {n : ℕ}

theorem pderiv_X_eq_ite [DecidableEq σ] (i j : σ) : pderiv i (X j : MvPolynomial σ R) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h]

theorem pderiv_prod [DecidableEq ι] (I : Finset ι) (p : ι → MvPolynomial σ R) :
    pderiv i (∏ j ∈ I, p j) = ∑ j ∈ I, (∏ k ∈ I.erase j, p k) * pderiv i (p j) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [prod_insert hj, pderiv_mul, sum_insert hj, erase_insert hj, mul_comm, ih, mul_sum]
    refine congrArg _ (sum_congr rfl fun k hk => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hk hj).symm, prod_insert (mt mem_of_mem_erase hj), mul_assoc]

theorem pderiv_comm (i j : σ) (p : MvPolynomial σ R) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  · ext s; simp [coeff_pderiv, h, h.symm, add_right_comm s (Finsupp.single i 1), mul_right_comm _ ((s i : R) + 1)]

theorem add_single_mem_support_of_pderiv (h : s ∈ (pderiv i p).support) : s + Finsupp.single i 1 ∈ p.support :=
  mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv p s ▸ mem_support_iff.1 h))

theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
  totalDegree_le_iff.2 fun s hs => Nat.le_sub_of_add_le <| by
    simpa [Finsupp.sum_id_add] using le_totalDegree (add_single_mem_support_of_pderiv hs)

/-- The chain rule. -/
theorem pderiv_bind₁ [Fintype τ] (q : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    pderiv i (bind₁ q p) = ∑ k, bind₁ q (pderiv k p) * pderiv i (q k) := by
  classical
  induction p using induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr, add_mul, sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, pderiv_mul, pderiv_X_eq_ite]
    simp [hp, add_mul, sum_add_distrib, apply_ite (bind₁ q), sum_mul, mul_right_comm _ (q k)]

/-- The chain rule along a curve. -/
theorem derivative_aeval [Fintype σ] (c : σ → Polynomial R) (p : MvPolynomial σ R) :
    (aeval c p).derivative = ∑ i, aeval c (pderiv i p) * (c i).derivative := by
  classical
  induction p using induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr, add_mul, sum_add_distrib]
  | mul_X p k hp =>
    simp only [pderiv_mul, pderiv_X_eq_ite]
    simp [hp, add_mul, sum_add_distrib, apply_ite (aeval c), sum_mul, mul_right_comm _ (c k)]

end MvPolynomial
