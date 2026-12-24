import Shared.Probability.Gaussian.Basic

/-! # Numerical values of the Gaussian functions

Fifteen decimals of `1 / √(2π)`, and the series `Φ(x) = 1/2 + φ(x) (x + x³/3 + x⁵/(3·5) + ⋯)` with a bound on its
remainder. -/

open Finset Real
open scoped Nat

namespace Bisection

theorem inv_sqrt_two_pi_bounds : 0.398942280401432 ≤ (√(2 * π))⁻¹ ∧ (√(2 * π))⁻¹ ≤ 0.398942280401433 := by
  rw [← sqrt_inv, le_sqrt' (by norm_num), sqrt_le_left (by norm_num), inv_eq_one_div, le_div_iff₀ two_pi_pos,
    div_le_iff₀ two_pi_pos]
  constructor <;> linarith [pi_gt_d20, pi_lt_d20]

/-- The terms `0, …, n` of the series `x + x³/3 + x⁵/(3·5) + ⋯`. -/
noncomputable def cdfSeries (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1), x ^ (2 * k + 1) / (2 * k + 1)‼

/-- The derivatives of the terms telescope. -/
theorem hasDerivAt_normalPDF_mul_cdfSeries (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => normalPDF y * cdfSeries n y) (normalPDF x * (1 - x ^ (2 * n + 2) / (2 * n + 1)‼)) x := by
  have term (k : ℕ) :=
    (hasDerivAt_normalPDF x).fun_mul ((hasDerivAt_pow (2 * k + 1) x).div_const ((2 * k + 1)‼ : ℝ))
  simp only [cdfSeries, mul_sum]
  refine (HasDerivAt.fun_sum fun k _ => term k).congr_deriv ?_
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.add_sub_cancel, show (2 * (n + 1) + 1)‼ = (2 * n + 3) * (2 * n + 1)‼ from rfl]
    push_cast
    field_simp
    ring

/-- The series for the Gaussian distribution function, with a bound on the remainder. -/
theorem abs_normalCDF_sub_series_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |normalCDF x - normalPDF x * cdfSeries n x - 1 / 2| ≤ x ^ (2 * n + 3) / (2 * n + 1)‼ := by
  have slope (y : ℝ) (hy : y ∈ Set.Icc 0 x) :
      |normalPDF y - normalPDF y * (1 - y ^ (2 * n + 2) / (2 * n + 1)‼)| ≤ 1 * (x ^ (2 * n + 2) / (2 * n + 1)‼) := by
    obtain ⟨h0, h1⟩ := hy
    have := normalPDF_pos y
    rw [mul_one_sub, sub_sub_cancel, abs_of_nonneg (by positivity)]
    gcongr
    linarith [normalPDF_le_half y]
  have meanValue := abs_sub_le_mul_of_hasDerivAt
    (fun y _ => (hasDerivAt_normalCDF y).fun_sub (hasDerivAt_normalPDF_mul_cdfSeries n y)) slope ⟨le_rfl, hx⟩
    ⟨hx, le_rfl⟩
  have atZero : cdfSeries n 0 = 0 := by simp [cdfSeries]
  simp only [normalCDF_zero, atZero, mul_zero, sub_zero, abs_of_nonneg hx] at meanValue
  exact meanValue.trans_eq (by ring)

end Bisection
