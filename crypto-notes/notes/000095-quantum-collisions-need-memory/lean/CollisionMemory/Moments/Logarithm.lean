import CollisionMemory.Moments.Fourier
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Logb

/-!
# The one logarithm in the moment bound

The gain at the frequency `ξ` is about `ξ/n`, so the mean of its inverse is a harmonic sum. Each scale contributes a constant.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset Real

section Gain
variable {n : ℕ} [NeZero n] {r : ℝ}

theorem gain_sq (r : ℝ) (ξ : ZMod n) :
    gain r ξ ^ 2 = ((1 + r) * sin (π * mirror ξ / n)) ^ 2 + ((1 - r) * cos (π * mirror ξ / n)) ^ 2 := by
  have angle : ZMod.stdAddChar ξ = Complex.exp ((2 * (π * ξ.valMinAbs / n) : ℝ) * Complex.I) := by
    conv_lhs => rw [← ξ.coe_valMinAbs, ZMod.stdAddChar_coe]
    exact congrArg _ (by push_cast; ring)
  have re : (ZMod.stdAddChar ξ).re = 2 * cos (π * mirror ξ / n) ^ 2 - 1 := by
    rw [angle, Complex.exp_ofReal_mul_I_re, ← cos_two_mul, ← cos_abs]
    simp [mirror, abs_div, abs_of_pos pi_pos]
  rw [gain, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, AddChar.norm_apply, Complex.normSq_ofReal,
    Complex.conj_ofReal, Complex.re_mul_ofReal, re]
  linear_combination -(1 + r) ^ 2 * sin_sq_add_cos_sq (π * mirror ξ / n)

theorem mul_sin_le_gain (r : ℝ) (ξ : ZMod n) : (1 + r) * sin (π * mirror ξ / n) ≤ gain r ξ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (gain_sq r ξ).ge) (norm_nonneg _)

theorem one_sub_le_gain (r_nonneg : 0 ≤ r) (ξ : ZMod n) : 1 - r ≤ gain r ξ := by
  simpa [gain, abs_of_nonneg r_nonneg] using norm_sub_norm_le (ZMod.stdAddChar ξ) r

end Gain

theorem one_le_mul_sin {t : ℝ} (pos : 0 < t) (le : t ≤ π / 2) : 1 ≤ (t⁻¹ + 2 / 7 * t) * sin t := by
  have small : t ^ 2 ≤ 5 / 2 := by nlinarith [pi_lt_d2]
  calc 1 ≤ 1 + t ^ 2 * (5 / 2 - t ^ 2) / 21 :=
        le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.2 small)) (by norm_num))
    _ = (t⁻¹ + 2 / 7 * t) * (t - t ^ 3 / 6) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sin_gt_sub_cube pos).le (by positivity)

theorem harmonic_le (P : ℕ) : ∑ m ∈ range P, ((m : ℝ) + 1)⁻¹ ≤ log (2 * P + 1) := by
  induction P with
  | zero => simp
  | succ P ih =>
    have step := le_log_one_add_of_nonneg (x := 2 / (2 * P + 1)) (by positivity)
    rw [show 2 * (2 / (2 * (P : ℝ) + 1)) / (2 / (2 * P + 1) + 2) = ((P : ℝ) + 1)⁻¹ by field_simp; ring,
      show 1 + 2 / (2 * (P : ℝ) + 1) = (2 * (P + 1) + 1) / (2 * P + 1) by field_simp; ring,
      log_div (by positivity) (by positivity)] at step
    rw [sum_range_succ]
    push_cast
    linarith

theorem triangle_le (P : ℕ) : ∑ m ∈ range P, ((m : ℝ) + 1) ≤ (2 * P + 1) ^ 2 / 8 := by
  induction P with
  | zero => norm_num
  | succ P ih =>
    rw [sum_range_succ]
    push_cast
    linarith

/-- The constant `c` of Step 4 of Lemma 10.6: twice the mean of the inverse gain. -/
def loss (r : ℝ) (P : ℕ) : ℝ := 2 * (∑ ξ : ZMod (2 * P + 1), (gain r ξ)⁻¹) / (2 * P + 1 : ℕ)

/-- The inverse gain, in terms of the distance of the frequency from 0. -/
theorem inv_gain_le {r : ℝ} (r_nonneg : 0 ≤ r) (r_lt : r < 1) {P : ℕ} (ξ : ZMod (2 * P + 1)) :
    (gain r ξ)⁻¹ ≤ if mirror ξ = 0 then (1 - r)⁻¹ else
      (1 + r)⁻¹ * ((2 * P + 1) / π * (mirror ξ : ℝ)⁻¹ + 2 / 7 * π / (2 * P + 1) * mirror ξ) := by
  have low := one_sub_le_gain r_nonneg ξ
  split_ifs with zero
  · exact inv_anti₀ (sub_pos.2 r_lt) low
  have high := mul_sin_le_gain r ξ
  have pos : (0 : ℝ) < mirror ξ := Nat.cast_pos.2 (Nat.pos_of_ne_zero zero)
  have half : (mirror ξ : ℝ) ≤ P := Nat.cast_le.2 (ξ.natAbs_valMinAbs_le.trans (by omega))
  push_cast at high
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  refine (one_le_mul_sin (t := π * mirror ξ / (2 * P + 1)) (by positivity) ?_).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left high (by positivity)))
  · rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left half pi_pos.le, pi_pos]
  · generalize sin (π * mirror ξ / (2 * P + 1)) = s
    field_simp

theorem loss_le {r : ℝ} (r_nonneg : 0 ≤ r) (r_lt : r < 1) (P : ℕ) :
    loss r P ≤ 2 / (1 - r) / (2 * P + 1) + 2 / (1 + r) * (2 * log (2 * P + 1) / π + π / 14) := by
  have gap := sub_pos.2 r_lt
  have total := sum_le_sum (s := univ) fun ξ _ => inv_gain_le r_nonneg r_lt (P := P) ξ
  rw [sum_mirror P fun a _ => if a = 0 then (1 - r)⁻¹ else
    (1 + r)⁻¹ * ((2 * P + 1) / π * (a : ℝ)⁻¹ + 2 / 7 * π / (2 * P + 1) * a), ← sum_range_succ (n := P),
    sum_range_succ' _ P] at total
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, ← mul_sum, sum_add_distrib, Nat.cast_succ] at total
  have each : (1 + r)⁻¹ * ((2 * P + 1) / π * ∑ m ∈ range P, ((m : ℝ) + 1)⁻¹ +
      2 / 7 * π / (2 * P + 1) * ∑ m ∈ range P, ((m : ℝ) + 1)) ≤
      (1 + r)⁻¹ * ((2 * P + 1) / π * log (2 * P + 1) + 2 / 7 * π / (2 * P + 1) * ((2 * P + 1) ^ 2 / 8)) := by
    gcongr
    exacts [harmonic_le P, triangle_le P]
  simp only [sum_add_distrib] at each
  rw [loss, div_le_iff₀ (by positivity)]
  calc _ ≤ 2 * ((1 - r)⁻¹ + 2 * ((1 + r)⁻¹ *
        ((2 * P + 1) / π * log (2 * P + 1) + 2 / 7 * π / (2 * P + 1) * ((2 * P + 1) ^ 2 / 8)))) := by linarith
    _ = _ := by
      push_cast
      generalize log (2 * (P : ℝ) + 1) = l
      field_simp
      ring

/-- With the paper's damping, the loss is at most a third of `Λ`. Here `x = d/S`. -/
theorem exists_damping {x : ℝ} (one_le : 1 ≤ x) :
    ∃ r P, 0 ≤ r ∧ r < 1 ∧ 1 - r = 1 / (360 * x) * (1 + r) ∧ loss r P ≤ (4 / 3 * logb 2 x + 15) / 3 := by
  have x_pos : 0 < x := by linarith
  obtain ⟨P, below, above⟩ : ∃ P : ℕ, P ≤ 255 * x ∧ 255 * x < P + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have r_nonneg : 0 ≤ 1 - 2 / (360 * x + 1) := sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  have r_lt : 1 - 2 / (360 * x + 1) < 1 := sub_lt_self _ (by positivity)
  have plus : 1 + (1 - 2 / (360 * x + 1)) = 720 * x / (360 * x + 1) := by field_simp; ring
  refine ⟨_, P, r_nonneg, r_lt, by rw [plus, sub_sub_cancel]; field_simp; ring, (loss_le r_nonneg r_lt P).trans ?_⟩
  have lg_nonneg : 0 ≤ logb 2 x := logb_nonneg one_lt_two one_le
  have log_two : log 2 ≤ 0.694 := log_two_lt_d9.le.trans (by norm_num)
  have length : log (2 * P + 1) ≤ (9 + logb 2 x) * 0.694 := calc
    _ ≤ log (2 ^ 9 * x) := log_le_log (by positivity) (by linarith)
    _ = (9 + logb 2 x) * log 2 := by
      rw [log_mul (by positivity) x_pos.ne', log_pow, logb, add_mul, div_mul_cancel₀ _ log_two_pos.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left log_two (by positivity)
  have lowest : 2 / (1 - (1 - 2 / (360 * x + 1))) / (2 * P + 1) ≤ 0.71 := by
    rw [sub_sub_cancel, div_div_cancel₀ two_ne_zero, div_le_iff₀ (by positivity)]
    linarith
  have factor : 2 / (1 + (1 - 2 / (360 * x + 1))) ≤ 361 / 360 := by
    rw [plus, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have scales : 2 * log (2 * P + 1) / π + π / 14 ≤ 0.4421 * logb 2 x + 4.23 := by
    have : 2 * log (2 * P + 1) / π ≤ 2 * ((9 + logb 2 x) * 0.694) / 3.14 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) pi_gt_d2.le
    norm_num only at this ⊢
    linarith [pi_lt_d2]
  have rest := (mul_le_mul_of_nonneg_left scales (by rw [plus]; positivity : 0 ≤ 2 / (1 + (1 - 2 / (360 * x + 1))))).trans
    (mul_le_mul_of_nonneg_right factor (by positivity))
  linarith

end CollisionMemory.Moments
