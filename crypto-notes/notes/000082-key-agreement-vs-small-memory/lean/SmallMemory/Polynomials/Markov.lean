import Shared.LinearAlgebra.MarkovCoefficients
import Shared.LinearAlgebra.Sums

/-!
# A polynomial that is bounded on a long range (Lemma 7.2)

The paper uses V. A. Markov's inequality for higher derivatives with Taylor's formula. We need that inequality only at zero, where
it bounds the coefficients, and add these up.
-/

noncomputable section
namespace SmallMemory
open Finset Polynomial Real
variable {p : ℝ[X]} {D r : ℕ} {M : ℝ}

/-- Markov's bound on the coefficients, applied to `p (M y²)`. -/
theorem abs_coeff_le (degree : p.natDegree ≤ D) (hM : 0 < M) (bounded : ∀ x, 0 ≤ x → x ≤ M → |p.eval x| ≤ 1) (i : ℕ) :
    |p.coeff i| ≤ (4 * D ^ 2 / M) ^ i / (2 * i).factorial := by
  let q := expand ℝ 2 (p.comp (C M * X))
  have eval (y : ℝ) : q.eval y = p.eval (M * y ^ 2) := by simp [q]
  have coeff : q.coeff (2 * i) = p.coeff i * M ^ i := by rw [coeff_expand_mul' two_pos, comp_C_mul_X_coeff]
  have small : q.natDegree ≤ 2 * D := by rw [natDegree_expand, natDegree_comp, natDegree_C_mul_X M hM.ne']; omega
  have markov := abs_coeff_le_of_bounded (M := 1) small (fun y hy => eval y ▸ bounded _ (by positivity)
    (mul_le_of_le_one_right hM.le (by nlinarith [hy.1, hy.2]))) (2 * i)
  rw [coeff, abs_mul, abs_of_pos (pow_pos hM i), pow_mul, one_mul] at markov
  rw [div_pow, div_right_comm, le_div_iff₀ (pow_pos hM i)]
  exact markov.trans_eq (by push_cast; ring_nf)

/-- From `r` on the bounds fall geometrically, and Stirling's formula pays for the sum. -/
theorem sum_pow_div_factorial_two_mul_le {x : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) (small : x ≤ 2 * r ^ 2) (last : ℕ) :
    ∑ i ∈ Icc r last, x ^ i / (2 * i).factorial ≤ (exp 1 ^ 2 * x / (4 * r ^ 2)) ^ r := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have stirling : 2 * (4 * r ^ 2 / exp 1 ^ 2) ^ r ≤ ((2 * r).factorial : ℝ) := by
    refine le_trans (mul_le_mul ?_ (le_of_eq ?_) (by positivity) (sqrt_nonneg _)) (Stirling.le_factorial_stirling (2 * r))
    · exact le_sqrt_of_sq_le (by push_cast; nlinarith [two_le_pi])
    · rw [pow_mul]; push_cast; ring_nf
  refine (Real.sum_le_of_ratio_le (x := 1 / 2) (by norm_num) (by norm_num) (by positivity) fun i hi _ => ?_).trans ?_
  · have ri : (r : ℝ) ≤ i := by exact_mod_cast hi
    calc x ^ (i + 1) / (2 * (i + 1)).factorial = x / ((2 * i + 2) * (2 * i + 1)) * (x ^ i / (2 * i).factorial) := by
          rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, div_mul_div_comm]
          push_cast
          congr 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; nlinarith) (by positivity)
  · calc x ^ r / (2 * r).factorial / (1 - 1 / 2) ≤ x ^ r / (2 * (4 * r ^ 2 / exp 1 ^ 2) ^ r) / (1 - 1 / 2) := by gcongr
      _ = _ := by simp only [div_pow, mul_pow]; field_simp; ring

/-- **Lemma 7.2.** If a polynomial of low degree is bounded on a long range and its first coefficients are small, then it has a small
value at 1. -/
theorem eval_one_le (degree : p.natDegree ≤ D) (hM : 1 ≤ M) (bounded : ∀ x, 0 ≤ x → x ≤ M → |p.eval x| ≤ 1) (hr : 1 ≤ r) :
    p.eval 1 ≤ ∑ i ∈ range r, |p.coeff i| + (exp 1 ^ 2 * D ^ 2 / (M * r ^ 2)) ^ r := by
  have M0 : 0 < M := by linarith
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  rcases le_total 1 (exp 1 ^ 2 * D ^ 2 / (M * r ^ 2)) with large | small
  · linarith [one_le_pow₀ (n := r) large, le_of_abs_le (bounded 1 zero_le_one hM),
      sum_nonneg fun i (_ : i ∈ range r) => abs_nonneg (p.coeff i)]
  have falls : 4 * D ^ 2 / M ≤ 2 * r ^ 2 := by
    have : 2 ≤ exp 1 ^ 2 := by nlinarith [add_one_le_exp 1]
    rw [div_le_one (by positivity)] at small
    rw [div_le_iff₀ M0]
    nlinarith [sq_nonneg (D : ℝ)]
  calc p.eval 1 ≤ ∑ i ∈ range (r + D + 1), |p.coeff i| := by
        rw [eval_eq_sum_range' (show p.natDegree < r + D + 1 by omega)]
        exact sum_le_sum fun i _ => by simpa using le_abs_self _
    _ = ∑ i ∈ range r, |p.coeff i| + ∑ i ∈ Icc r (r + D), |p.coeff i| := (sum_range_add_sum_Ico _ (by omega)).symm
    _ ≤ _ := add_le_add le_rfl <| (sum_le_sum fun i _ => abs_coeff_le degree M0 bounded i).trans <|
        (sum_pow_div_factorial_two_mul_le (by positivity) hr falls _).trans_eq (by congr 1; field_simp)

end SmallMemory
