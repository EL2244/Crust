import Shared.Probability.Basic
import Shared.Probability.Fourier.ComplexMean

/-!
# From the transform of a score to the probability of one value

Chernoff's bound overestimates the tail of a score by a factor of about 15, which we cannot afford six times over.
Fourier inversion removes this factor. The paper integrates over the angle; here we average over 1000 angles.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Real
variable {Ω : Type} {μ : Law Ω} {S : Ω → ℤ} {s : ℤ}

/-- The mean of exp(-ζ S). -/
def transform (μ : Law Ω) (S : Ω → ℤ) (ζ : ℂ) : ℂ := μ.cex fun a => Complex.exp (-(ζ * S a))

theorem ex_exp_le_norm_transform (μ : Law Ω) (S : Ω → ℤ) (α : ℝ) :
    (μ.ex fun a => exp (-α * S a)) ≤ ‖transform μ S ⟨α, 0⟩‖ := by
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  rw [transform, Law.re_cex]
  exact μ.ex_congr fun a => by simp [Complex.exp_re]

/-- The powers of a root of unity add to zero, unless they are all 1. -/
theorem sum_cos_nonneg {M : ℕ} (hM : M ≠ 0) (d : ℤ) : 0 ≤ ∑ j ∈ range M, cos (π * j / M * (2 * d)) := by
  have angle (j : ℕ) : π * j / M * (2 * d) = 2 * π * d / M * j + 0 := by ring
  simp only [angle]
  by_cases! whole : ∃ k : ℤ, 2 * π * d / M = k * (2 * π)
  · obtain ⟨k, hk⟩ := whole
    exact sum_nonneg fun j _ => zero_le_one.trans ((cos_eq_one_iff _).2 ⟨k * j, by rw [hk]; push_cast; ring⟩).ge
  · rw [sum_cos M whole, show M * (2 * π * d / M) / 2 = d * π by field_simp, sin_int_mul_pi, zero_mul, zero_div]

/-- Fourier inversion, for a score that always has the parity of `s`. -/
theorem pr_eq_le_sum_transform (even : ∀ a, 2 ∣ s - S a) (α : ℝ) {M : ℕ} (hM : M ≠ 0) :
    M * μ.pr (S · = s) ≤ ∑ j ∈ range M, exp (α * s) * ‖transform μ S ⟨α, π * j / M⟩‖ := by
  have wave (θ : ℝ) : (μ.ex fun a => exp (α * (s - S a)) * cos (θ * (s - S a))) ≤
      exp (α * s) * ‖transform μ S ⟨α, θ⟩‖ := by
    have norm : ‖Complex.exp ((⟨α, θ⟩ : ℂ) * s)‖ = exp (α * s) := by simp [Complex.norm_exp]
    rw [← norm, ← norm_mul]
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    rw [transform, ← Law.cex_const_mul, Law.re_cex]
    refine μ.ex_congr fun a => ?_
    rw [← Complex.exp_add, ← sub_eq_add_neg, ← mul_sub, Complex.exp_re]
    simp
  refine le_trans ?_ (sum_le_sum fun j _ => wave _)
  rw [← Law.ex_sum, Law.pr_eq, ← Law.ex_const_mul]
  refine μ.ex_mono fun a => ?_
  split_ifs with h
  · simp [h]
  · obtain ⟨d, hd⟩ := even a
    have difference : (s : ℝ) - S a = 2 * d := by exact_mod_cast hd
    rw [mul_zero, ← mul_sum, difference]
    exact mul_nonneg (exp_pos _).le (sum_cos_nonneg hM d)

/-- An angle that is at least `d` steps away from 0 and from π. -/
theorem sq_le_sin_sq {j d : ℕ} (small : d ≤ 4) (left : d ≤ j) (right : j + d ≤ 1000) :
    0.000009868 * (d : ℝ) ^ 2 ≤ sin (π * j / 1000) ^ 2 := by
  rcases d.eq_zero_or_pos with rfl | positive
  · simpa using sq_nonneg _
  have d0 : (0 : ℝ) < d := by exact_mod_cast positive
  have d4 : (d : ℝ) ≤ 4 := by exact_mod_cast small
  have left' : π * d ≤ π * j := mul_le_mul_of_nonneg_left (by exact_mod_cast left) pi_pos.le
  have right' : π * (j + d) ≤ π * 1000 := mul_le_mul_of_nonneg_left (by exact_mod_cast right) pi_pos.le
  have step := mul_le_mul_of_nonneg_right pi_gt_d4.le d0.le
  have monotone : sin (0.0031415 * d) ≤ sin (π * j / 1000) := by
    rcases le_total (π * j / 1000) (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)
    · rw [← sin_pi_sub (π * j / 1000)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have cube : (d : ℝ) ^ 2 * d ≤ 4 ^ 2 * d := by gcongr
  have series := sin_gt_sub_cube (x := 0.0031415 * d) (by positivity)
  have lower : 0.0031414 * d ≤ sin (π * j / 1000) := by linarith
  linarith [pow_le_pow_left₀ (by positivity) lower 2, sq_nonneg (d : ℝ)]

theorem sum_by_distance (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range (4 + N + 3), f (min (min j (4 + N + 3 - j)) 4) = f 0 + 2 * f 1 + 2 * f 2 + 2 * f 3 + N * f 4 := by
  rw [sum_range_add, sum_range_add,
    sum_congr (s₁ := range 4) (g := f) rfl fun j hj => congrArg f (by have := mem_range.1 hj; omega),
    sum_congr (s₁ := range N) (g := fun _ => f 4) rfl fun j hj => congrArg f (by have := mem_range.1 hj; omega),
    sum_congr (s₁ := range 3) (g := fun j => f (3 - j)) rfl fun j hj => congrArg f (by have := mem_range.1 hj; omega)]
  simp [sum_range_succ]
  ring

/-- If the transform falls off like exp(-C sin²θ) near the real axis, then one value is much less likely than
Chernoff's bound exp(α s) A says. -/
theorem pr_eq_le_of_decay (even : ∀ a, 2 ∣ s - S a) {α A C r : ℝ} (hA : 0 ≤ A) (hr : exp (-(C * 0.000009868)) ≤ r)
    (decay : ∀ θ v, 0 ≤ v → v ≤ 0.000158 → v ≤ sin θ ^ 2 → ‖transform μ S ⟨α, θ⟩‖ ≤ A * exp (-(C * v))) :
    μ.pr (S · = s) ≤ (1 + 2 * r + 2 * r ^ 4 + 2 * r ^ 9 + 993 * r ^ 16) / 1000 * (exp (α * s) * A) := by
  have angle (j d : ℕ) (small : d ≤ 4) (left : d ≤ j) (right : j + d ≤ 1000) :
      ‖transform μ S ⟨α, π * j / (4 + 993 + 3 : ℕ)⟩‖ ≤ A * r ^ d ^ 2 := by
    have square : (d : ℝ) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast small) 2
    rw [show ((4 + 993 + 3 : ℕ) : ℝ) = 1000 by norm_num]
    refine (decay _ _ (by positivity) (by linarith) (sq_le_sin_sq small left right)).trans
      (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (pow_le_pow_left₀ (exp_pos _).le hr _)) hA)
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have total := ((pr_eq_le_sum_transform (μ := μ) even α (M := 4 + 993 + 3) (by norm_num)).trans
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (angle j (min (min j (4 + 993 + 3 - j)) 4) (by omega) (by omega) (by have := mem_range.1 hj; omega))
      (exp_pos _).le)).trans_eq (sum_by_distance (fun d => exp (α * s) * (A * r ^ d ^ 2)) 993)
  norm_num at total
  linarith

end ConstantNoise.Failure
