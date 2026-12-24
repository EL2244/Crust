import Shared.LinearAlgebra.Markov

/-! # The coefficients of a bounded polynomial

V. Markov's theorem: if a polynomial of degree `n` is bounded by `1` on `[-1, 1]`, then each coefficient is at most the
corresponding one of `T n` or `T (n - 1)`, and so at most `n ^ j / j!`. In the variable `-x ^ 2`, the origin is an endpoint
for the even and odd parts of the polynomial, and there the comparison principle applies. -/

open Set Real
open scoped Nat

namespace Polynomial

open Chebyshev

variable {p : ℝ[X]} {M : ℝ}

private theorem pow_add_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    2 * (j + 1) * (a + 1) ^ j + a ^ (j + 1) ≤ (a + 2) ^ (j + 1) ∧ 2 * (a + 1) ^ (j + 1) ≤ (a + 2) ^ (j + 1) + a ^ (j + 1) := by
  induction j with
  | zero => constructor <;> norm_num <;> linarith
  | succ j ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ a + 1 by linarith)
    have h₂ := mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ a + 1 by linarith)
    have h₃ : 0 ≤ 2 * (j + 1) * (a + 1) ^ j := by positivity
    simp only [pow_succ, Nat.cast_succ] at *
    constructor <;> linarith [ih.1, ih.2]

theorem Chebyshev.abs_coeff_T_le : ∀ n j : ℕ, |(T ℝ n).coeff j| ≤ n ^ j / j !
  | n, 0 => by simpa [coeff_zero_eq_eval_zero] using abs_eval_T_real_le_one (n : ℤ) (x := 0) (by simp)
  | 0, j + 1 => by simp [coeff_one]
  | 1, 1 => by simp
  | 1, j + 2 => by rw [Nat.cast_one, T_one, coeff_X, ite_eq_right (by omega), abs_zero]; positivity
  | n + 2, j + 1 => by
    have h₁ := (le_div_iff₀ (by positivity)).1 (abs_coeff_T_le (n + 1) j)
    have h₂ := (le_div_iff₀ (by positivity)).1 (abs_coeff_T_le n (j + 1))
    rw [coeff_T_add_two]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two, le_div_iff₀ (by positivity)]
    rw [Nat.factorial_succ] at h₂ ⊢
    push_cast at h₁ h₂ ⊢
    linarith [mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ j + 1 by positivity), (pow_add_le (n.cast_nonneg (α := ℝ)) j).1]

private theorem eval_zero_iterate_derivative (p : ℝ[X]) (k : ℕ) : (derivative^[k] p).eval 0 = k ! * p.coeff k := by
  simp [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, Nat.descFactorial_self]

/-- The part of `p` of parity `e`, divided by `x ^ e`, as a polynomial in `-x ^ 2`. -/
private theorem exists_part {m e : ℕ} (he : e ≤ 1) (hp : p.natDegree ≤ 2 * m + e + 1) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧ (∀ k ≤ m, |q.coeff k| = |p.coeff (2 * k + e)|) ∧
      ∀ x, 2 * x ^ e * q.eval (-x ^ 2) = p.eval x + (-1) ^ e * p.eval (-x) := by
  refine ⟨∑ i ∈ Finset.range (m + 1), monomial i ((-1) ^ i * p.coeff (2 * i + e)),
    natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k hk => ?_, fun x => ?_⟩
  · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    exact ite_eq_right (by omega)
  · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    rw [ite_eq_left (by omega), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simp only [eval_finsetSum, eval_monomial, eval_eq_sum_range' (p := p) (n := 2 * (m + 1) + e) (by omega)]
  generalize m + 1 = r
  induction r with
  | zero => rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp
  | succ r ih =>
    have sign : x ^ e * ((-1) ^ r * (-x ^ 2) ^ r) = x ^ (2 * r + e) := by
      rw [← mul_pow, neg_one_mul, neg_neg, ← pow_mul, ← pow_add, add_comm]
    have parity : (-1) ^ e * (-x) ^ (2 * r + e) = x ^ (2 * r + e) := by
      rw [neg_pow x, ← mul_assoc, ← pow_add, show e + (2 * r + e) = 2 * (r + e) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [show 2 * (r + 1) + e = 2 * r + e + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, pow_succ _ (2 * r + e)]
    generalize 2 * r + e = N at *
    generalize (-x) ^ N = y at *
    linear_combination ih + 2 * p.coeff N * sign - (p.coeff N - x * p.coeff (N + 1)) * parity

/-- V. Markov's theorem. -/
theorem abs_coeff_le_chebyshev {m k e : ℕ} (he : e ≤ 1) (hk : k ≤ m) (hp : p.natDegree ≤ 2 * m + e + 1)
    (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) : |p.coeff (2 * k + e)| ≤ M * |(T ℝ (2 * m + e : ℕ)).coeff (2 * k + e)| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0 (by simp))
  obtain ⟨q, dq, cq, eq⟩ := exists_part he hp
  obtain ⟨Q, dQ, cQ, eQ⟩ := exists_part (m := m) he ((natDegree_T_le ℝ (2 * m + e)).trans (Nat.le_succ _))
  replace eQ (x : ℝ) : x ^ e * Q.eval (-x ^ 2) = (T ℝ (2 * m + e : ℕ)).eval x := by
    have := eQ x
    rw [T_eval_neg, Int.cast_negOnePow_natCast, ← mul_assoc, ← pow_add, show e + (2 * m + e) = 2 * (m + e) by ring,
      pow_mul, neg_one_sq, one_pow] at this
    linarith
  -- the extrema of the Chebyshev polynomial in `[0, 1]` are the `cos (θ i)`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ i, θ i = i * π / (2 * m + e : ℕ) := ⟨_, fun _ => rfl⟩
  have θnonneg (i : ℕ) : 0 ≤ θ i := by rw [hθ]; positivity
  have θle (i : ℕ) (hi : i ≤ m) : θ i ≤ π / 2 := by
    rw [hθ]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hi) pi_pos.le, mul_nonneg (e.cast_nonneg (α := ℝ)) pi_pos.le]
  have pos (i : ℕ) (hi : i ≤ m) : 0 < cos (θ i) ^ e := by
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · simp
    refine pow_pos (cos_pos_of_mem_Ioo ⟨by linarith [θnonneg i, pi_pos], ?_⟩) _
    rw [hθ, div_lt_iff₀ (by positivity)]
    push_cast
    linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hi) pi_pos.le, pi_pos]
  have key := abs_iterate_derivative_le_of_alternating (M := M * (-1) ^ m) (x := 0) (fun j => -cos (θ (m - j)) ^ 2) dq dQ
    (fun j hj => ?_) (fun j hj => ?_) k (neg_nonpos.2 (sq_nonneg _))
  · replace key := key.trans (le_abs_self _)
    simp only [eval_zero_iterate_derivative, abs_mul, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, abs_of_nonneg hM,
      cq k hk, cQ k hk] at key
    exact le_of_mul_le_mul_left (a := (k ! : ℝ)) (by linarith) (by positivity)
  · refine neg_lt_neg (pow_lt_pow_left₀ (cos_lt_cos_of_nonneg_of_le_pi (θnonneg _) (by linarith [θle (m - j) (by omega), pi_pos]) ?_)
      (cos_nonneg_of_mem_Icc ⟨by linarith [θnonneg (m - j), pi_pos], θle _ (by omega)⟩) two_ne_zero)
    rw [hθ, hθ]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 (by omega)) pi_pos) (Nat.cast_pos.2 (by omega))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [Nat.add_sub_cancel_left]
    have val : cos (θ i) ^ e * Q.eval (-cos (θ i) ^ 2) = (-1) ^ i := by
      rw [eQ, hθ]; exact eval_T_real_node (Finset.mem_Iic.2 (by omega))
    have sign : (-1 : ℝ) ^ (j + i) * ((-1) ^ j * (-1) ^ i) = 1 := by rw [← pow_add, ← mul_pow]; simp
    have size := abs_add_le (p.eval (cos (θ i))) ((-1) ^ e * p.eval (-cos (θ i)))
    rw [← eq, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (pos i (by omega)), abs_pow, abs_neg, abs_one, one_pow] at size
    rw [← val] at sign
    refine le_of_mul_le_mul_left ?_ (pos i (by omega))
    linarith [congrArg (M * ·) sign, h _ ⟨neg_one_le_cos (θ i), cos_le_one (θ i)⟩,
      h (-cos (θ i)) ⟨neg_le_neg (cos_le_one _), neg_le.1 (neg_one_le_cos _)⟩]

/-- If a polynomial of degree `n` is bounded by `M` on `[-1, 1]`, its `j`-th coefficient is at most `M n ^ j / j!`. -/
theorem abs_coeff_le_of_bounded {n : ℕ} (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) (j : ℕ) :
    |p.coeff j| ≤ M * (n ^ j / j !) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0 (by simp))
  rcases lt_or_ge n j with hj | hj
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj), abs_zero]
    positivity
  have := abs_coeff_le_chebyshev (m := (n - j % 2) / 2) (k := j / 2) (e := j % 2) (by omega) (by omega) (by omega) h
  rw [Nat.div_add_mod] at this
  refine this.trans (mul_le_mul_of_nonneg_left ((abs_coeff_T_le _ _).trans ?_) hM)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (by omega)) j) (by positivity)

/-- Its coefficients sum to at most `M e ^ n` in absolute value. -/
theorem sum_abs_coeff_le_of_bounded {n : ℕ} (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) (r : ℕ) :
    ∑ j ∈ Finset.range r, |p.coeff j| ≤ M * exp n := by
  refine (Finset.sum_le_sum fun j _ => abs_coeff_le_of_bounded hp h j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg n.cast_nonneg r) ((abs_nonneg _).trans (h 0 (by simp)))

end Polynomial
