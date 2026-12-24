import Vrf.Math.Edges.Line
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The parity bound, by Poisson summation -/
noncomputable section
namespace Vrf.Math.Edges
open Finset Real
variable {S N I a s : ℝ}

theorem summable_odd (ha : 0 < a) : Summable fun k : ℕ => exp (-(π ^ 2 * a * (2 * k + 1) ^ 2 / 2)) := by
  have h := summable_wt_nat (S := 1) (N := 4 * π ^ 2 * a) one_pos (by positivity) (2 * π ^ 2 * a)
  refine (h.mul_left (exp (-(π ^ 2 * a / 2)))).congr fun k => ?_
  rw [wt, ← exp_add]; congr 1; push_cast; ring

theorem poisson (hS : 0 < S) (hN : 0 < N) (I : ℝ) : |∑' n : ℤ, (-1 : ℝ) ^ n * wt S N I n| ≤
    2 * √(S / N) * √(2 * π) * exp (I ^ 2 / (2 * S * N)) * ∑' k : ℕ, exp (-(π ^ 2 * (S / N) * (2 * k + 1) ^ 2 / 2)) := by
  have hA : 0 < N / (2 * π * S) := by positivity
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have P := Complex.tsum_exp_neg_quadratic (a := (N / (2 * π * S) : ℝ)) (by simpa only [Complex.ofReal_re] using hA)
    ((-I / (2 * π * S) : ℝ) - Complex.I / 2)
  have L (n : ℤ) : Complex.exp (-π * ((N / (2 * π * S) : ℝ) : ℂ) * n ^ 2 +
      2 * π * (((-I / (2 * π * S) : ℝ) : ℂ) - Complex.I / 2) * n) = (((-1 : ℝ) ^ n * wt S N I n : ℝ) : ℂ) := by
    have e : ((-1 : ℂ)) ^ n = Complex.exp (n * -(π * Complex.I)) := by
      rw [Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [wt]; push_cast; rw [e, ← Complex.exp_add]; congr 1; field_simp; ring
  simp only [L] at P
  rw [← Complex.ofReal_tsum] at P
  have hs := (summable_odd (a := S / N) (by positivity)).hasSum.mul_left (exp (I ^ 2 / (2 * S * N)))
  have hz := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => exp (I ^ 2 / (2 * S * N)) * exp (-(π ^ 2 * (S / N) * (2 * n + 1) ^ 2 / 2)))
    (by simpa only [Int.cast_natCast] using hs)
    (by
      have e (k : ℕ) : (2 * ((-((k : ℤ) + 1) : ℤ) : ℝ) + 1) ^ 2 = (2 * k + 1) ^ 2 := by push_cast; ring
      simpa only [e] using hs)
  have R := tsum_of_norm_bounded (f := fun n : ℤ => Complex.exp (-π / ((N / (2 * π * S) : ℝ) : ℂ) *
      (n + Complex.I * (((-I / (2 * π * S) : ℝ) : ℂ) - Complex.I / 2)) ^ 2)) hz fun n => by
    rw [Complex.norm_exp, ← exp_add]
    refine le_of_eq (congrArg _ ?_)
    have : -π / ((N / (2 * π * S) : ℝ) : ℂ) * (n + Complex.I * (((-I / (2 * π * S) : ℝ) : ℂ) - Complex.I / 2)) ^ 2 =
        ((I ^ 2 / (2 * S * N) + -(π ^ 2 * (S / N) * (2 * n + 1) ^ 2 / 2) : ℝ) : ℂ) +
          ((π * (2 * n + 1) * I / N : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring
    rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have C : ‖1 / ((N / (2 * π * S) : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ = √(S / N) * √(2 * π) := by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hA, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
      ← sqrt_eq_rpow, ← sqrt_mul (by positivity), one_div, ← sqrt_inv]
    congr 1; field_simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, P, norm_mul, C]
  refine (mul_le_mul_of_nonneg_left R (by positivity)).trans_eq (by ring)

theorem excess_anti (ha : 1 / 9 ≤ a) (hs : a ≤ s) : excess s ≤ excess a := by
  have a0 : 0 < a := by linarith
  have s0 : 0 < s := by linarith
  have term (k : ℕ) : √s * exp (-(π ^ 2 * s * (2 * k + 1) ^ 2 / 2)) ≤ √a * exp (-(π ^ 2 * a * (2 * k + 1) ^ 2 / 2)) := by
    set c := π ^ 2 * (2 * k + 1) ^ 2 with hc
    have c9 : 9 ≤ c := by
      have h1 : 9 ≤ π ^ 2 := by nlinarith [pi_gt_three]
      have h2 : (1 : ℝ) ≤ (2 * k + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have h : √s ≤ √a * exp (c * (s - a) / 2) := by
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt a0.le, ← exp_nat_mul]
      have := add_one_le_exp ((2 : ℕ) * (c * (s - a) / 2))
      push_cast at this ⊢
      have h3 : 1 ≤ a * c := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this a0.le, mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hs)]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← exp_add]; congr 2; ring
  have h := ((summable_odd s0).mul_left √s).tsum_le_tsum term ((summable_odd a0).mul_left √a)
  rw [tsum_mul_left, tsum_mul_left] at h
  have e : exp (1 / (2 * s)) ≤ exp (1 / (2 * a)) := by gcongr
  have := mul_le_mul e h (mul_nonneg (sqrt_nonneg _) (tsum_nonneg fun _ => (exp_pos _).le)) (exp_pos _).le
  unfold excess
  nlinarith [mul_le_mul_of_nonneg_left this (sqrt_nonneg (2 * π))]

theorem parity : Parity := fun S N I a hS hN ha h => by
  have nn : 0 ≤ ∑' k : ℕ, exp (-(π ^ 2 * (S / N) * (2 * k + 1) ^ 2 / 2)) := tsum_nonneg fun _ => (exp_pos _).le
  refine le_trans ?_ (excess_anti ha ((le_div_iff₀ hN).2 h))
  unfold excess
  by_cases c : -N ≤ I ∧ I < N
  · rw [sum_central c, abs_sub_comm, ← (hasSum_tails hS hN I).tsum_eq]
    refine (poisson hS hN I).trans ?_
    have e : I ^ 2 / (2 * S * N) ≤ 1 / (2 * (S / N)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      field_simp
      nlinarith [c.1, c.2]
    gcongr ?_ * exp ?_ * _
  · rw [back, if_neg c, add_sub_cancel, sub_self, abs_zero]; positivity
end Vrf.Math.Edges
