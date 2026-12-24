import Shared.LinearAlgebra.Estimates

/-! # The weights of the Chebyshev filter

For `x ≥ 1` the Chebyshev polynomial `Tₘ(x cos θ)` is a sum of the waves `cos ((2k - m) θ)` with nonnegative weights. It is exponentially
large at `θ = 0`, and at most 1 as soon as `|x cos θ| ≤ 1`. So a mean of these waves tells `θ = 0` sharply from the other angles. -/

noncomputable section
namespace EKEX
open Real Finset
open Polynomial.Chebyshev hiding C S

/-- The expansion into waves. The induction needs the polynomials of both kinds, and a phase `φ`. -/
theorem chebyshev_waves {x : ℝ} (large : 1 ≤ x) (m : ℕ) : ∃ A B : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧ (∀ k, 0 ≤ B k) ∧ ∀ θ φ : ℝ,
    ∑ k ∈ range (m + 1), A k * cos ((2 * k - m) * θ + φ) =
      (T ℝ m).eval (x * cos θ) * cos φ - x * sin θ * (U ℝ (m - 1)).eval (x * cos θ) * sin φ ∧
    ∑ k ∈ range (m + 1), B k * cos ((2 * k - m) * θ + φ) = (U ℝ (m - 1)).eval (x * cos θ) * cos (φ - θ) := by
  induction m with
  | zero => exact ⟨fun _ => 1, fun _ => 0, by simp⟩
  | succ m ih =>
    obtain ⟨A, B, hA, hB, ih⟩ := ih
    have x0 : 0 ≤ x := by linarith
    have first (y : ℝ) : (T ℝ (m + 1 : ℕ)).eval y = y * (T ℝ m).eval y - (1 - y ^ 2) * (U ℝ (m - 1)).eval y := by
      rw [show ((m + 1 : ℕ) : ℤ) = m - 1 + 2 by omega, T_eq_X_mul_T_sub_pol_U, sub_add_cancel]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have second (y : ℝ) : (U ℝ ((m + 1 : ℕ) - 1)).eval y = (T ℝ m).eval y + y * (U ℝ (m - 1)).eval y := by simp [T_eq_U_sub_X_mul_U]
    refine ⟨fun k => if k = 0 then 0 else x * A (k - 1) + (x ^ 2 - 1) * B (k - 1), fun k => if k < m + 1 then A k + x * B k else 0,
      fun k => ?_, fun k => ?_, fun θ φ => ⟨?_, ?_⟩⟩
    · exact ite_nonneg le_rfl (add_nonneg (mul_nonneg x0 (hA _)) (mul_nonneg (by nlinarith) (hB _)))
    · exact ite_nonneg (add_nonneg (hA k) (mul_nonneg x0 (hB k))) le_rfl
    · trans x * ∑ k ∈ range (m + 1), A k * cos ((2 * k - m) * θ + (φ + θ)) +
        (x ^ 2 - 1) * ∑ k ∈ range (m + 1), B k * cos ((2 * k - m) * θ + (φ + θ))
      · rw [sum_range_succ' _ (m + 1), mul_sum, mul_sum, ← sum_add_distrib]
        simp only [Nat.succ_ne_zero, ite_true, ite_false, zero_mul, add_zero, Nat.add_sub_cancel]
        refine sum_congr rfl fun k _ => ?_
        rw [show (2 * (k + 1 : ℕ) - (m + 1 : ℕ)) * θ + φ = (2 * k - m) * θ + (φ + θ) by push_cast; ring]
        ring
      · rw [(ih θ _).1, (ih θ _).2, add_sub_cancel_right, cos_add, sin_add, first]
        linear_combination -x ^ 2 * (U ℝ (m - 1)).eval (x * cos θ) * cos φ * sin_sq_add_cos_sq θ + x * sin θ * sin φ * second (x * cos θ)
    · trans ∑ k ∈ range (m + 1), A k * cos ((2 * k - m) * θ + (φ - θ)) + x * ∑ k ∈ range (m + 1), B k * cos ((2 * k - m) * θ + (φ - θ))
      · rw [sum_range_succ _ (m + 1), mul_sum, ← sum_add_distrib]
        simp only [lt_irrefl, ite_false, zero_mul, add_zero]
        refine sum_congr rfl fun k hk => ?_
        rw [ite_eq_left (mem_range.1 hk), show (2 * k - (m + 1 : ℕ)) * θ + φ = (2 * k - m) * θ + (φ - θ) by push_cast; ring]
        ring
      · rw [(ih θ _).1, (ih θ _).2, cos_sub (φ - θ), second]
        ring

/-- **A mean of waves that is small away from zero.** -/
theorem exists_chebyshev_weights {a : ℝ} (nonneg : 0 ≤ a) (small : a < 1) (m : ℕ) :
    ∃ w : Fin (m + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∀ θ, a ^ 2 ≤ sin θ ^ 2 → |∑ k, w k * cos ((2 * (k : ℕ) - m) * θ)| ≤ 2 * exp (-(m * a)) := by
  obtain ⟨A, _, hA, -, waves⟩ := chebyshev_waves (one_le_cosh a) m
  have wave θ : ∑ k : Fin (m + 1), A k * cos ((2 * (k : ℕ) - m) * θ) = (T ℝ m).eval (cosh a * cos θ) := by
    simpa [sum_range] using (waves θ 0).1
  have large : exp (m * a) ≤ 2 * cosh (m * a) := by rw [cosh_eq]; linarith [exp_pos (-(m * a))]
  have pos := cosh_pos (m * a)
  refine ⟨fun k => A k / cosh (m * a), fun k => div_nonneg (hA k) pos.le, ?_, fun θ far => ?_⟩
  · rw [← sum_div, div_eq_one_iff_eq pos.ne']
    simpa using wave 0
  have tanh : sinh a ≤ a * cosh a := by
    have := exp_le_two_add_div_two_sub (x := a - -a) (by linarith) (by linarith)
    rw [exp_sub, div_le_div_iff₀ (exp_pos _) (by linarith)] at this
    rw [sinh_eq, cosh_eq]; linarith
  have inside := abs_eval_T_real_le_one m (x := cosh a * cos θ) (by
    rw [← sq_le_one_iff_abs_le_one, mul_pow, cos_sq']
    linarith [cosh_sq a, pow_le_pow_left₀ (sinh_nonneg_iff.2 nonneg) tanh 2, mul_le_mul_of_nonneg_left far (sq_nonneg (cosh a))])
  simp only [div_mul_eq_mul_div]
  rw [← sum_div, wave, abs_div, abs_of_pos pos, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ pos (exp_pos _)]
  exact (mul_le_of_le_one_left (exp_pos _).le inside).trans large

end EKEX
