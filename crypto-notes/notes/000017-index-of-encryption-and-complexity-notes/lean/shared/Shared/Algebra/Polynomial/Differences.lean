import Shared.Algebra.Polynomial.Taylor

/-! The finite differences of a polynomial, and Newton's expansion. -/

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] {p : R[X]} {n : ℕ}

/-- The `n`-th difference of a polynomial of degree at most `n` is constant. -/
theorem fwdDiff_iter_eval (hp : p.natDegree ≤ n) (h y : R) : (fwdDiff h)^[n] p.eval y = n.factorial * h ^ n * p.coeff n := by
  induction n generalizing p with
  | zero => rw [eq_C_of_natDegree_le_zero hp]; simp
  | succ n ih =>
    have hc (k : ℕ) (hk : n ≤ k) : (taylor h p - p).coeff k = (k + 1) * p.coeff (k + 1) * h := by
      rw [coeff_sub, taylor_coeff, eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le p k).trans_lt (by omega))]
      simp [sum_range_succ, hasseDeriv_coeff, add_comm 1 k]
    have he : fwdDiff h p.eval = (taylor h p - p).eval := _root_.funext fun x => by rw [eval_sub, taylor_eval, fwdDiff]
    rw [Function.iterate_succ_apply, he, ih (natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
      rw [hc k hk.le, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul]), hc n le_rfl, Nat.factorial_succ]
    push_cast
    ring

theorem sum_neg_one_pow_mul_choose_mul_eval (hp : p.natDegree ≤ n) (h y : R) :
    ∑ k ∈ range (n + 1), (-1) ^ (n - k) * n.choose k * p.eval (y + k * h) = n.factorial * h ^ n * p.coeff n := by
  rw [← fwdDiff_iter_eval hp h y, fwdDiff_iter_eq_sum_shift]
  simp

/-- Alternating binomial coefficients annihilate the polynomials of degree less than `n`. -/
theorem alternating_sum_choose_mul_eval (hp : p.natDegree < n) : ∑ k ∈ range (n + 1), (-1) ^ k * n.choose k * p.eval (k : R) = 0 := by
  have h := sum_neg_one_pow_mul_choose_mul_eval hp.le (-1) n
  rw [coeff_eq_zero_of_natDegree_lt hp, mul_zero] at h
  rw [← sum_range_reflect, ← h]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range_succ_iff.1 hk
  rw [Nat.add_sub_cancel, Nat.choose_symm hk, Nat.cast_sub hk, mul_neg_one, sub_eq_add_neg]

/-- Newton's expansion of a polynomial of degree at most `n` in the binomial coefficients. -/
theorem eval_natCast_eq_sum_choose (hp : p.natDegree ≤ n) (m : ℕ) :
    p.eval (m : R) = ∑ k ∈ range (n + 1), m.choose k * (fwdDiff 1)^[k] p.eval 0 := by
  have h := shift_eq_sum_fwdDiff_iter 1 p.eval m 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at h
  refine h.trans ((sum_subset (range_mono (by omega : m + 1 ≤ m + n + 1)) fun k _ hk => ?_).trans
    (sum_subset (range_mono (by omega)) fun k _ hk => ?_).symm) <;> rw [mem_range] at hk
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · rw [fwdDiff_iter_eval (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]

/-- A binomial coefficient is a polynomial in its upper argument. -/
theorem exists_eval_eq_choose (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    ∃ p : K[X], p.natDegree = k ∧ ∀ m : ℕ, p.eval (m : K) = m.choose k := by
  have hk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  refine ⟨C (k.factorial : K)⁻¹ * descPochhammer K k, ?_, fun m => ?_⟩
  · rw [natDegree_C_mul (inv_ne_zero hk), descPochhammer_natDegree]
  · rw [eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div, div_eq_inv_mul]

end Polynomial
