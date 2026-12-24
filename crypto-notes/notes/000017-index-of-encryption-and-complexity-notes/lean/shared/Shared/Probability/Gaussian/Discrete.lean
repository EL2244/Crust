import Shared.Probability.Gaussian.Basic
import Shared.Probability.Measure.PoissonSummation

/-!
# The discrete Gaussian on the integers

By Poisson summation the Gaussian weight of a coset of `ℤ` is largest for `ℤ` itself, and hardly depends on the coset once
the width is about 1. The first fact makes the discrete Gaussian subgaussian.
-/

noncomputable section

open MeasureTheory Real

variable {σ : ℝ}

theorem gaussianWeight_pos (σ x : ℝ) : 0 < gaussianWeight σ x := exp_pos _
@[simp] theorem gaussianWeight_zero (σ : ℝ) : gaussianWeight σ 0 = 1 := by simp [gaussianWeight]
@[simp] theorem gaussianWeight_neg (σ x : ℝ) : gaussianWeight σ (-x) = gaussianWeight σ x := by simp [gaussianWeight]

theorem continuous_gaussianWeight (σ : ℝ) : Continuous (gaussianWeight σ) := by
  unfold gaussianWeight
  fun_prop

@[fun_prop] protected theorem Continuous.gaussianWeight {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) (σ : ℝ) :
    Continuous fun a => gaussianWeight σ (f a) := (continuous_gaussianWeight σ).comp hf

@[fun_prop] protected theorem Measurable.gaussianWeight {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) (σ : ℝ) :
    Measurable fun a => gaussianWeight σ (f a) := (continuous_gaussianWeight σ).measurable.comp hf

private theorem weight_le (hσ : 0 < σ) (k : ℤ) (c : ℝ) :
    |gaussianWeight σ (k - c)| ≤ exp (σ ^ 2 / 2 + |c|) * exp (-1) ^ k.natAbs := by
  rw [gaussianWeight, abs_exp, ← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_natAbs, Int.cast_abs]
  refine le_trans (b := σ ^ 2 / 2 - |k - c|) ?_ (by linarith [abs_sub_abs_le_abs_sub (k : ℝ) c])
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (|k - c| - σ ^ 2), sq_abs (k - c)]

private theorem summable_bound (C : ℝ) : Summable fun k : ℤ => C * exp (-1) ^ k.natAbs :=
  (hasSum_pow_natAbs (exp_pos _).le (exp_lt_one_iff.2 (by norm_num))).summable.mul_left C

theorem summable_gaussianWeight_sub (hσ : 0 < σ) (c : ℝ) : Summable fun k : ℤ => gaussianWeight σ (k - c) :=
  (summable_bound _).of_abs_le (weight_le hσ · c)

theorem summable_gaussianWeight (hσ : 0 < σ) : Summable fun k : ℤ => gaussianWeight σ k := by
  simpa using summable_gaussianWeight_sub hσ 0

theorem tsum_gaussianWeight_sub_pos (hσ : 0 < σ) (c : ℝ) : 0 < ∑' k : ℤ, gaussianWeight σ (k - c) :=
  (summable_gaussianWeight_sub hσ c).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem one_le_tsum_gaussianWeight (hσ : 0 < σ) : 1 ≤ ∑' k : ℤ, gaussianWeight σ k := by
  simpa using (summable_gaussianWeight hσ).le_tsum 0 fun _ _ => (exp_pos _).le

/-! ## Poisson summation -/

/-- The Fourier transform of the Gaussian function. -/
theorem integral_gaussianWeight_mul_cos (hσ : 0 < σ) (c t : ℝ) :
    ∫ x, gaussianWeight σ (x - c) * cos (t * x) = σ * √(2 * π) * (exp (-(t * σ) ^ 2 / 2) * cos (t * c)) := by
  have h := integral_comp_affine (f := fun x => gaussianWeight σ (x - c) * cos (t * x)) (by fun_prop) hσ.ne' c
  rw [abs_of_pos hσ, eq_inv_mul_iff_mul_eq₀ hσ.ne'] at h
  rw [← h, ← integral_cos_stdNormal, integral_stdNormal (by fun_prop), mul_assoc, ← integral_const_mul √(2 * π)]
  refine congrArg _ (integral_congr fun x => ?_)
  rw [add_sub_cancel_right, gaussianWeight_eq, inv_mul_cancel_left₀ hσ.ne', normalPDF_def, ← mul_assoc,
    mul_div_cancel₀ _ sqrt_two_pi_pos.ne', mul_add, mul_assoc]

private theorem ratio_lt_one (hσ : 0 < σ) : exp (-(2 * π ^ 2 * σ ^ 2)) < 1 :=
  exp_lt_one_iff.2 (neg_neg_of_pos (by have := pi_pos; positivity))

private theorem dual_le (σ c : ℝ) (m : ℤ) :
    |exp (-(2 * π ^ 2 * σ ^ 2 * m ^ 2)) * cos (2 * π * m * c)| ≤ exp (-(2 * π ^ 2 * σ ^ 2)) ^ m.natAbs := by
  have square : (m.natAbs : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  rw [abs_mul, abs_exp, ← exp_nat_mul]
  refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans (exp_le_exp.2 ?_)
  linarith [mul_le_mul_of_nonneg_left square (sq_nonneg (π * σ))]

/-- Poisson summation for the Gaussian. -/
theorem hasSum_gaussianWeight_dual (hσ : 0 < σ) (c : ℝ) :
    HasSum (fun m : ℤ => exp (-(2 * π ^ 2 * σ ^ 2 * m ^ 2)) * cos (2 * π * m * c))
      ((∑' k : ℤ, gaussianWeight σ (k - c)) / (σ * √(2 * π))) := by
  have dual := (hasSum_pow_natAbs (exp_pos _).le (ratio_lt_one hσ)).summable.of_abs_le (dual_le σ c)
  refine dual.hasSum.congr_value ?_
  rw [tsum_eq_tsum_integral_cos (f := fun x => gaussianWeight σ (x - c)) (by fun_prop)
    (summable_bound (exp (σ ^ 2 / 2 + (|c| + 1)))) (fun k x hx => ?_) (fun m => ?_) (dual.mul_left (σ * √(2 * π))),
    tsum_mul_left, mul_div_cancel_left₀ _ (mul_pos hσ sqrt_two_pi_pos).ne']
  · rw [show x + k - c = k - (c - x) by ring]
    exact (weight_le hσ k _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [abs_sub c x])) (by positivity))
  · rw [integral_gaussianWeight_mul_cos hσ]
    congr 3
    ring

/-- No coset of the integers is heavier than the integers. -/
theorem tsum_gaussianWeight_sub_le (hσ : 0 < σ) (c : ℝ) : ∑' k : ℤ, gaussianWeight σ (k - c) ≤ ∑' k : ℤ, gaussianWeight σ k := by
  have termwise (m : ℤ) : exp (-(2 * π ^ 2 * σ ^ 2 * m ^ 2)) * cos (2 * π * m * c) ≤
      exp (-(2 * π ^ 2 * σ ^ 2 * m ^ 2)) * cos (2 * π * m * 0) := by
    rw [mul_zero, cos_zero]
    exact mul_le_mul_of_nonneg_left (cos_le_one _) (exp_pos _).le
  have h := hasSum_le termwise (hasSum_gaussianWeight_dual hσ c) (hasSum_gaussianWeight_dual hσ 0)
  simpa only [sub_zero, div_le_div_iff_of_pos_right (mul_pos hσ sqrt_two_pi_pos)] using h

theorem le_tsum_gaussianWeight (hσ : 0 < σ) : σ * √(2 * π) ≤ ∑' k : ℤ, gaussianWeight σ k := by
  have h := sum_le_hasSum {0} (fun _ _ => by simp [(exp_pos _).le]) (hasSum_gaussianWeight_dual hσ 0)
  rw [le_div_iff₀ (mul_pos hσ sqrt_two_pi_pos)] at h
  simpa using h

/-- Smoothing: the weight of any coset is close to the integral `σ √(2π)`. -/
theorem abs_tsum_gaussianWeight_div_sub_one_le (hσ : 0 < σ) (c : ℝ) :
    |(∑' k : ℤ, gaussianWeight σ (k - c)) / (σ * √(2 * π)) - 1| ≤
      2 * exp (-(2 * π ^ 2 * σ ^ 2)) / (1 - exp (-(2 * π ^ 2 * σ ^ 2))) := by
  refine (((hasSum_gaussianWeight_dual hσ c).sub (hasSum_ite_eq 0 1)).norm_le_of_bounded
    ((hasSum_pow_natAbs (exp_pos _).le (ratio_lt_one hσ)).sub (hasSum_ite_eq 0 1)) fun m => ?_).trans_eq ?_
  · split_ifs with h
    · simp [h]
    · simpa only [sub_zero, norm_eq_abs] using dual_le σ c m
  · rw [div_sub_one (sub_pos.2 (ratio_lt_one hσ)).ne']
    ring

/-- Smoothing in round numbers, for a width of at least 1. -/
theorem abs_tsum_gaussianWeight_div_sub_one_le_exp (hσ : 1 ≤ σ) (c : ℝ) :
    |(∑' k : ℤ, gaussianWeight σ (k - c)) / (σ * √(2 * π)) - 1| ≤ exp (-σ ^ 2) / 2 := by
  have pos : 0 < σ := by linarith
  have σ2 : 1 ≤ σ ^ 2 := one_le_pow₀ hσ
  have π2 : 2 ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ two_pos.le two_le_pi 2
  have small : exp (-(2 * π ^ 2 * σ ^ 2)) * (7 + 1) ≤ exp (-σ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp 7) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right π2 (sq_nonneg σ)]
  have le : exp (-σ ^ 2) ≤ 1 := exp_le_one_iff.2 (by linarith)
  refine (abs_tsum_gaussianWeight_div_sub_one_le pos c).trans ?_
  rw [div_le_iff₀ (sub_pos.2 (ratio_lt_one pos))]
  linarith [mul_le_mul_of_nonneg_right le (exp_pos (-(2 * π ^ 2 * σ ^ 2))).le, exp_pos (-(2 * π ^ 2 * σ ^ 2))]

/-- For a width of at least 1, every coset is almost as heavy as the integers. -/
theorem le_tsum_gaussianWeight_sub (hσ : 1 ≤ σ) (c : ℝ) :
    (1 - exp (-σ ^ 2)) * ∑' k : ℤ, gaussianWeight σ k ≤ ∑' k : ℤ, gaussianWeight σ (k - c) := by
  have pos : 0 < σ * √(2 * π) := mul_pos (by linarith) sqrt_two_pi_pos
  have lower := (abs_le.1 (abs_tsum_gaussianWeight_div_sub_one_le_exp hσ c)).1
  have upper := (abs_le.1 (abs_tsum_gaussianWeight_div_sub_one_le_exp hσ 0)).2
  rw [le_sub_iff_add_le, le_div_iff₀ pos] at lower
  simp only [sub_zero, sub_le_iff_le_add, div_le_iff₀ pos] at upper
  linarith [mul_le_mul_of_nonneg_left (le_tsum_gaussianWeight (σ := σ) (by linarith)) (exp_pos (-σ ^ 2)).le]

/-! ## The discrete Gaussian -/

theorem discreteGaussianMass_pos (hσ : 0 < σ) (x : ℤ) : 0 < discreteGaussianMass σ x :=
  div_pos (exp_pos _) (one_pos.trans_le (one_le_tsum_gaussianWeight hσ))

@[simp] theorem discreteGaussianMass_neg (σ : ℝ) (x : ℤ) : discreteGaussianMass σ (-x) = discreteGaussianMass σ x := by
  simp [discreteGaussianMass]

theorem hasSum_discreteGaussianMass (hσ : 0 < σ) : HasSum (discreteGaussianMass σ) 1 :=
  ((summable_gaussianWeight hσ).hasSum.div_const _).congr_value (div_self (one_pos.trans_le (one_le_tsum_gaussianWeight hσ)).ne')

/-- The discrete Gaussian is subgaussian. -/
theorem discreteGaussianMass_mgf (hσ : 0 < σ) (t : ℝ) :
    ∃ M ≤ exp (σ ^ 2 * t ^ 2 / 2), HasSum (fun k : ℤ => discreteGaussianMass σ k * exp (t * k)) M := by
  have pos := one_pos.trans_le (one_le_tsum_gaussianWeight hσ)
  refine ⟨_, mul_le_of_le_one_left (exp_pos _).le ((div_le_one pos).2 (tsum_gaussianWeight_sub_le hσ (σ ^ 2 * t))),
    (((summable_gaussianWeight_sub hσ _).hasSum.div_const _).mul_right _).congr_fun fun k => ?_⟩
  rw [discreteGaussianMass, div_mul_eq_mul_div, div_mul_eq_mul_div, gaussianWeight, gaussianWeight, ← exp_add, ← exp_add]
  congr 2
  field_simp
  ring

/-- The tail of the discrete Gaussian. -/
theorem discreteGaussianMass_tail (hσ : 0 < σ) {B : ℝ} (hB : 0 ≤ B) :
    ∑' k : ℤ, (if B ≤ |(k : ℝ)| then discreteGaussianMass σ k else 0) ≤ 2 * gaussianWeight σ B := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ≥ 0, B = σ ^ 2 * t := ⟨B / σ ^ 2, by positivity, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨M, hM, right⟩ := discreteGaussianMass_mgf hσ t
  obtain ⟨N, hN, left⟩ := discreteGaussianMass_mgf hσ (-t)
  refine (hasSum_le (fun k => ?_) ((hasSum_discreteGaussianMass hσ).summable.ite _).hasSum
    ((right.add left).div_const (exp (t * (σ ^ 2 * t))))).trans ?_
  · have pos := discreteGaussianMass_pos hσ k
    split_ifs with h
    · rw [le_div_iff₀ (exp_pos _), ← mul_add]
      refine mul_le_mul_of_nonneg_left ((exp_le_exp.2 (mul_le_mul_of_nonneg_left h ht)).trans ?_) pos.le
      rcases abs_choice (k : ℝ) with e | e <;> simp [e, (exp_pos _).le]
    · positivity
  · have e : -(σ ^ 2 * t) ^ 2 / (2 * σ ^ 2) + t * (σ ^ 2 * t) = σ ^ 2 * t ^ 2 / 2 := by
      field_simp
      ring
    rw [div_le_iff₀ (exp_pos _), gaussianWeight, mul_assoc, ← exp_add, e]
    rw [neg_sq] at hN
    linarith
