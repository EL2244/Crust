import Shared.Probability.Measure.Series
/-!
# Poisson summation for a Gaussian on the integers

This is the real part of Jacobi's transformation formula, `Complex.tsum_exp_neg_quadratic`.
-/
noncomputable section
namespace LatticeGap.Line
open Real

/-- The Gaussian function on a line whose unit vector has squared length `a`. -/
def bell (a x : ℝ) : ℝ := exp (-π * (a * x ^ 2))

variable {a : ℝ}

theorem bell_pos (a x : ℝ) : 0 < bell a x := exp_pos _

theorem summable_bell (ha : 0 < a) (c : ℝ) : Summable fun k : ℤ => bell a (k + c) :=
  (HurwitzZeta.hasSum_int_evenKernel c ha).summable.congr fun k => congrArg exp (by ring)

private theorem tsum_mul_cos (ha : 0 < a) (c : ℝ) (θ : ℤ → ℝ) :
    ∑' k : ℤ, bell a (k + c) * cos (θ k) = (∑' k : ℤ, bell a (k + c) * Complex.exp (θ k * .I)).re := by
  rw [Complex.re_tsum (.of_norm (by simpa using (summable_bell ha c).abs))]
  simp

/-- Poisson summation in one dimension. -/
theorem poisson (ha : 0 < a) (c t φ : ℝ) : ∑' k : ℤ, bell a (k + c) * cos (2 * π * (t * (k + c)) + φ) =
    (∑' m : ℤ, bell a⁻¹ (m + t) * cos (φ - 2 * π * (m * c))) / √a := by
  have jacobi := congrArg (Complex.exp (-π * a * c ^ 2 + (2 * π * t * c + φ) * .I) * ·)
    (Complex.tsum_exp_neg_quadratic (a := a) ha (t * .I - a * c))
  have root : (a : ℂ) ^ (1 / 2 : ℂ) = √a := by simp [sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
  rw [root, one_div_mul_eq_div, ← mul_div_assoc, ← tsum_mul_left, ← tsum_mul_left] at jacobi
  rw [tsum_mul_cos ha, tsum_mul_cos (inv_pos.2 ha), ← Complex.div_ofReal_re]
  simp only [bell, Complex.ofReal_exp, ← Complex.exp_add] at jacobi ⊢
  refine congrArg _ (((tsum_congr fun k => congrArg _ ?_).trans jacobi).trans
    (congrArg (· / (√a : ℂ)) ((tsum_comp_neg _).symm.trans (tsum_congr fun m => congrArg _ ?_))))
  · push_cast
    ring
  · have : (a : ℂ) ≠ 0 := mod_cast ha.ne'
    push_cast
    grind [Complex.I_sq]

/-- The mass of the integers at the width `√a` is at most `1 + √a`. -/
theorem tsum_bell_le (ha : 0 < a) : ∑' k : ℤ, bell a⁻¹ k ≤ 1 + √a := by
  have geometric {a : ℝ} (ha : 0 < a) : ∑' k : ℤ, bell a⁻¹ k ≤ 1 + a := by
    have ratio : exp (-π * a⁻¹) ≤ a / (a + 2) := by
      rw [neg_mul, exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div, add_div, div_self ha.ne', div_eq_mul_inv]
      linarith [add_one_le_exp (π * a⁻¹), mul_le_mul_of_nonneg_right two_le_pi (inv_pos.2 ha).le]
    have sum := summable_bell (inv_pos.2 ha) 0
    simp only [add_zero] at sum
    refine (hasSum_le (fun k => ?_) sum.hasSum (hasSum_pow_natAbs (r := a / (a + 2)) (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith)))).trans_eq (by field_simp; ring)
    have square : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [← sq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le ratio _)
    rw [bell, ← exp_nat_mul, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left square (mul_pos pi_pos (inv_pos.2 ha)).le]
  have root := sqrt_pos.2 ha
  have square := mul_self_sqrt ha.le
  rcases le_total √a 1 with small | large
  · linarith [geometric ha, mul_le_mul_of_nonneg_left small root.le]
  · have h := poisson (inv_pos.2 ha) 0 0 0
    simp only [add_zero, zero_mul, mul_zero, sub_zero, cos_zero, mul_one] at h
    rw [h, sqrt_inv, div_inv_eq_mul]
    have : a⁻¹ * √a ≤ 1 := (inv_mul_le_iff₀ ha).2 (by linarith [mul_le_mul_of_nonneg_left large root.le])
    linarith [mul_le_mul_of_nonneg_right (geometric (inv_pos.2 ha)) root.le]

end LatticeGap.Line
