import Shared.Probability.Entropy.Binary
import Shared.LinearAlgebra.MeanValue

/-! # The binary entropy function: continuity, the derivative, and estimates near one half -/

noncomputable section

open Real

variable {p δ ρ : ℝ}

theorem hasDerivAt_binaryEntropy (h0 : p ≠ 0) (h1 : p ≠ 1) : HasDerivAt binaryEntropy (logb 2 (1 - p) - logb 2 p) p := by
  rw [funext binaryEntropy_eq_binEntropy_div, logb, logb, ← sub_div]
  exact (hasDerivAt_binEntropy h0 h1).div_const _

@[fun_prop] theorem continuous_binaryEntropy : Continuous binaryEntropy := by
  rw [funext binaryEntropy_eq_binEntropy_div]
  fun_prop

theorem continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc 0 1) := continuous_binaryEntropy.continuousOn

/-- Every value in `[0, 1]` is the entropy of a coin. -/
theorem exists_binaryEntropy_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ∃ p, 0 ≤ p ∧ p ≤ 1 / 2 ∧ binaryEntropy p = y := by
  obtain ⟨p, hp, e⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1 / 2) (by norm_num)
    (continuousOn_binaryEntropy.mono fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩)
    (show y ∈ _ from ⟨binaryEntropy_zero.trans_le h0, h1.trans binaryEntropy_half.ge⟩)
  exact ⟨p, hp.1, hp.2, e⟩

/-! ## The entropy missing from a bit of bias `δ` -/

private def gap (δ : ℝ) : ℝ := (1 - binaryEntropy ((1 - δ) / 2)) * (2 * log 2)
private def gap' (δ : ℝ) : ℝ := log (1 + δ) - log (1 - δ)

private theorem gap_zero : gap 0 = 0 := by rw [gap, sub_zero, binaryEntropy_half, sub_self, zero_mul]
private theorem gap'_zero : gap' 0 = 0 := by simp [gap']

private theorem continuous_gap : Continuous gap := by
  unfold gap
  fun_prop

private theorem hasDerivAt_gap (h : |δ| < 1) : HasDerivAt gap (gap' δ) δ := by
  obtain ⟨low, high⟩ := abs_lt.1 h
  have inner := ((hasDerivAt_id' δ).const_sub 1).div_const 2
  refine ((((hasDerivAt_binaryEntropy (p := (1 - δ) / 2) (ne_of_gt (by linarith)) (ne_of_lt (by linarith))).comp
    (h := fun x => (1 - x) / 2) δ inner).const_sub 1).mul_const (2 * log 2)).congr_deriv ?_
  rw [show 1 - (1 - δ) / 2 = (1 + δ) / 2 by ring, logb_div (ne_of_gt (by linarith)) two_ne_zero,
    logb_div (ne_of_gt (by linarith)) two_ne_zero, gap', ← logb_mul_log (x := 1 + δ) one_lt_two,
    ← logb_mul_log (x := 1 - δ) one_lt_two]
  ring

private theorem hasDerivAt_gap' (h : |δ| < 1) : HasDerivAt gap' (2 / (1 - δ ^ 2)) δ := by
  obtain ⟨low, high⟩ := abs_lt.1 h
  have plus : 1 + δ ≠ 0 := ne_of_gt (by linarith)
  have minus : 1 - δ ≠ 0 := ne_of_gt (by linarith)
  refine ((((hasDerivAt_id' δ).const_add 1).log plus).sub (((hasDerivAt_id' δ).const_sub 1).log minus)).congr_deriv ?_
  rw [div_sub_div _ _ plus minus]
  exact congrArg₂ (· / ·) (by ring) (by ring)

/-- A convex function on `[-1, 1]` with a double zero at the origin is nonnegative. -/
private theorem nonneg_of_convex {f f' f'' : ℝ → ℝ} (cont : ContinuousOn f (Set.Icc (-1) 1))
    (first : ∀ x, |x| < 1 → HasDerivAt f (f' x) x) (second : ∀ x, |x| < 1 → HasDerivAt f' (f'' x) x)
    (convex : ∀ x, |x| < 1 → 0 ≤ f'' x) (zero : f 0 = 0) (zero' : f' 0 = 0) (h : |δ| ≤ 1) : 0 ≤ f δ := by
  have inside {x : ℝ} (h : x ∈ interior (Set.Icc (-1) 1)) : |x| < 1 := abs_lt.2 (by rwa [interior_Icc] at h)
  have := (convexOn_of_hasDerivAt2_nonneg' cont (fun x h => first x (inside h)) (fun x h => second x (inside h))
    fun x h => convex x (inside h)).tangent_le (first 0 (by simp)) ⟨by norm_num, zero_le_one⟩ (abs_le.1 h)
  rwa [zero, zero', zero_mul, add_zero] at this

theorem sq_div_le_one_sub_binaryEntropy (h : |δ| ≤ 1) : δ ^ 2 / (2 * log 2) ≤ 1 - binaryEntropy ((1 - δ) / 2) := by
  rw [div_le_iff₀ (mul_pos two_pos log_two_pos), ← sub_nonneg]
  refine nonneg_of_convex (f := fun x => gap x - x ^ 2) (f' := fun x => gap' x - 2 * x) (f'' := fun x => 2 / (1 - x ^ 2) - 2 * 1)
    (continuous_gap.sub (continuous_pow 2)).continuousOn
    (fun x hx => ((hasDerivAt_gap hx).sub (hasDerivAt_pow 2 x)).congr_deriv (by simp))
    (fun x hx => (hasDerivAt_gap' hx).sub ((hasDerivAt_id' x).const_mul 2)) (fun x hx => ?_)
    (by simp [gap_zero]) (by simp [gap'_zero]) h
  rw [sub_nonneg, le_div_iff₀ (sub_pos.2 ((sq_lt_one_iff_abs_lt_one x).2 hx))]
  linarith [sq_nonneg x]

/-- Multiplying the bias by `ρ` multiplies the missing entropy by at most `ρ²`. -/
theorem one_sub_binaryEntropy_mul_le (hρ : |ρ| ≤ 1) (h : |δ| ≤ 1) :
    1 - binaryEntropy ((1 - ρ * δ) / 2) ≤ ρ ^ 2 * (1 - binaryEntropy ((1 - δ) / 2)) := by
  have shrink (x : ℝ) : |ρ * x| ≤ |x| := (abs_mul ρ x).trans_le (mul_le_of_le_one_left (abs_nonneg x) hρ)
  have line (x : ℝ) := (hasDerivAt_id' x).const_mul ρ
  refine le_of_mul_le_mul_right ?_ (mul_pos two_pos log_two_pos)
  rw [mul_assoc (ρ ^ 2), ← sub_nonneg]
  refine nonneg_of_convex (f := fun x => ρ ^ 2 * gap x - gap (ρ * x)) (f' := fun x => ρ ^ 2 * gap' x - gap' (ρ * x) * (ρ * 1))
    (f'' := fun x => ρ ^ 2 * (2 / (1 - x ^ 2)) - 2 / (1 - (ρ * x) ^ 2) * (ρ * 1) * (ρ * 1))
    ((continuous_const.mul continuous_gap).sub (continuous_gap.comp (continuous_const.mul continuous_id))).continuousOn
    (fun x hx => ((hasDerivAt_gap hx).const_mul _).sub
      ((hasDerivAt_gap ((shrink x).trans_lt hx)).comp (h := (ρ * ·)) x (line x)))
    (fun x hx => ((hasDerivAt_gap' hx).const_mul _).sub
      (((hasDerivAt_gap' ((shrink x).trans_lt hx)).comp (h := (ρ * ·)) x (line x)).mul_const _))
    (fun x hx => ?_) (by simp [gap_zero]) (by simp [gap'_zero]) h
  have le : 2 / (1 - (ρ * x) ^ 2) ≤ 2 / (1 - x ^ 2) := div_le_div_of_nonneg_left zero_le_two
    (sub_pos.2 ((sq_lt_one_iff_abs_lt_one x).2 hx)) (sub_le_sub_left (sq_le_sq.2 (shrink x)) 1)
  linarith [mul_le_mul_of_nonneg_left le (sq_nonneg ρ)]

theorem one_sub_binaryEntropy_le_sq (h : |δ| ≤ 1) : 1 - binaryEntropy ((1 - δ) / 2) ≤ δ ^ 2 := by
  simpa only [mul_one, sub_self, zero_div, binaryEntropy_zero, sub_zero] using one_sub_binaryEntropy_mul_le h abs_one.le
theorem four_mul_le_binaryEntropy (h0 : 0 ≤ p) (h1 : p ≤ 1) : 4 * p * (1 - p) ≤ binaryEntropy p := by
  have h := one_sub_binaryEntropy_le_sq (δ := 1 - 2 * p) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [show (1 - (1 - 2 * p)) / 2 = p by ring] at h
  linarith
theorem binaryEntropy_le_one_sub_sq (h0 : 0 ≤ p) (h1 : p ≤ 1) : binaryEntropy p ≤ 1 - (1 - 2 * p) ^ 2 / (2 * log 2) := by
  have h := sq_div_le_one_sub_binaryEntropy (δ := 1 - 2 * p) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [show (1 - (1 - 2 * p)) / 2 = p by ring] at h
  exact le_sub_comm.1 h
