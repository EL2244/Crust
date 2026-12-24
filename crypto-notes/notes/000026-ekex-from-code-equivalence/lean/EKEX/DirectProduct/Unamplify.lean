import Mathlib
import EKEX.DirectProduct.Wave
import Shared.Probability.Basic

/-! # From amplified probabilities back to small ones -/

noncomputable section
namespace EKEX.Wave
open Finset Real
variable {X : Type}

theorem sq_sub_le_sin_sq {t : ℝ} (nonneg : 0 ≤ t) (small : t ≤ 1) : t ^ 2 - t ^ 4 / 3 ≤ sin t ^ 2 := by
  rcases nonneg.eq_or_lt with rfl | pos
  · simp
  have cube : t ^ 3 ≤ t := by nlinarith [mul_nonneg nonneg (mul_nonneg (sub_nonneg.mpr small) (add_nonneg nonneg zero_le_one))]
  have := pow_le_pow_left₀ (by linarith) (sin_gt_sub_cube pos).le 2
  linarith [sq_nonneg (t ^ 3)]

/-- A small probability, times m², is a combination of its amplifications by odd multiples of m. -/
theorem abs_sin_sq_sub_le {t m : ℝ} (nonneg : 0 ≤ t) (small : t ≤ 1 / 255) (near : (m * t) ^ 2 ≤ 0.49) :
    |m ^ 2 * sin t ^ 2 - ∑ j ∈ range 8, coefficient j * sin ((2 * j + 1) * (m * t)) ^ 2| ≤ 0.000033 := by
  have wave := abs_le.mp (abs_sq_sub_le near)
  have upper := mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := t)) (sq_nonneg m)
  have lower := mul_le_mul_of_nonneg_left (sq_sub_le_sin_sq nonneg (by linarith)) (sq_nonneg m)
  have gap := mul_le_mul near (pow_le_pow_left₀ nonneg small 2) (sq_nonneg _) (by norm_num)
  generalize ∑ j ∈ range 8, coefficient j * sin ((2 * j + 1) * (m * t)) ^ 2 = s at wave
  exact abs_le.mpr ⟨by linarith [wave.1], by linarith [wave.2]⟩

/-- If the mean of ξ sin² (m ϑ) differs by at most `a r + b m + c` between two laws, where `r` bounds sin² (m ϑ), then the mean
of ξ sin² ϑ differs by about `(a + c) ϑ₀² + 2 b ϑ₀`. -/
theorem unamplify (μ ν : Law X) {ϑ ξ : X → ℝ} {ϑ₀ a b c : ℝ} (pos : 0 < ϑ₀) (small : ϑ₀ ≤ 1 / 255)
    (angle : ∀ x, 0 ≤ ϑ x ∧ ϑ x ≤ ϑ₀) (sign : ∀ x, |ξ x| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (amplified : ∀ m : ℕ, Odd m → m * ϑ₀ ≤ 11 → ∀ r, (∀ x, sin (m * ϑ x) ^ 2 ≤ r) →
      |(μ.ex fun x => ξ x * sin (m * ϑ x) ^ 2) - ν.ex fun x => ξ x * sin (m * ϑ x) ^ 2| ≤ a * r + b * m + c) :
    |(μ.ex fun x => ξ x * sin (ϑ x) ^ 2) - ν.ex fun x => ξ x * sin (ϑ x) ^ 2| ≤
      (1.258 * a + 2.765 * c + 0.000139) * ϑ₀ ^ 2 + 2.138 * b * ϑ₀ := by
  obtain ⟨m, odd, low, high⟩ : ∃ m : ℕ, Odd m ∧ 0.692 ≤ m * ϑ₀ ∧ m * ϑ₀ ≤ 0.7 := by
    have twice : 0 < 2 * ϑ₀ := by positivity
    have below := (le_div_iff₀ twice).mp (Nat.floor_le (div_nonneg (show 0 ≤ 0.7 - ϑ₀ by linarith) twice.le))
    have above := (div_lt_iff₀ twice).mp (Nat.lt_floor_add_one ((0.7 - ϑ₀) / (2 * ϑ₀)))
    exact ⟨2 * ⌊(0.7 - ϑ₀) / (2 * ϑ₀)⌋₊ + 1, ⟨_, rfl⟩, by push_cast; linarith, by push_cast; linarith⟩
  have near (x : X) : (m * ϑ x) ^ 2 ≤ 0.49 :=
    (pow_le_pow_left₀ (mul_nonneg m.cast_nonneg (angle x).1)
      ((mul_le_mul_of_nonneg_left (angle x).2 m.cast_nonneg).trans high) 2).trans (by norm_num)
  let mean (ω : Law X) (j : ℕ) : ℝ := ω.ex fun x => ξ x * sin ((2 * j + 1) * (m * ϑ x)) ^ 2
  have expand (ω : Law X) :
      |(m : ℝ) ^ 2 * (ω.ex fun x => ξ x * sin (ϑ x) ^ 2) - ∑ j ∈ range 8, coefficient j * mean ω j| ≤ 0.000033 := by
    simp only [mean, ← Law.ex_const_mul, ← Law.ex_sum]
    refine ω.abs_ex_sub_le_const fun x => ?_
    simp only [mul_left_comm _ (ξ x)]
    rw [← mul_sum, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign x)).trans (abs_sin_sq_sub_le (angle x).1 ((angle x).2.trans small) (near x))
  have each (j : ℕ) (lt : j ∈ range 8) :
      |mean μ j - mean ν j| ≤ a * (if j = 0 then 0.43 else 1) + b * ((2 * j + 1) * m) + c := by
    have few : (j : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp lt)
    have := amplified ((2 * j + 1) * m) (Odd.mul ⟨j, rfl⟩ odd) (by push_cast; nlinarith) (if j = 0 then 0.43 else 1) fun x => by
      split_ifs with first
      · have cosine := pow_le_pow_left₀ (by norm_num)
          ((show 0.755 ≤ 1 - (m * ϑ x) ^ 2 / 2 by linarith [near x]).trans one_sub_sq_div_two_le_cos) 2
        rw [first, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
        linarith [sin_sq_add_cos_sq (m * ϑ x)]
      · exact sin_sq_le_one _
    simpa only [mean, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_assoc] using this
  have total : |∑ j ∈ range 8, coefficient j * mean μ j - ∑ j ∈ range 8, coefficient j * mean ν j| ≤
      0.602 * a + 1.479 * (b * m) + 1.3233 * c := by
    simp only [← sum_sub_distrib, ← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j lt =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (each j lt) (abs_nonneg _))).trans ?_)
    norm_num [sum_range_succ, coefficient, abs_div]
    linarith [mul_nonneg hb m.cast_nonneg]
  have big : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr odd.pos) 2
  have scaled : |(m : ℝ) ^ 2 * ((μ.ex fun x => ξ x * sin (ϑ x) ^ 2) - ν.ex fun x => ξ x * sin (ϑ x) ^ 2)| ≤
      0.602 * a + 1.479 * (b * m) + 1.3233 * c + 0.000066 := by
    obtain ⟨_, _⟩ := abs_le.mp (expand μ)
    obtain ⟨_, _⟩ := abs_le.mp (expand ν)
    obtain ⟨_, _⟩ := abs_le.mp total
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos big] at scaled
  refine le_of_mul_le_mul_left (scaled.trans ?_) big
  have square := pow_le_pow_left₀ (by norm_num) low 2
  linarith [mul_le_mul_of_nonneg_left square ha, mul_le_mul_of_nonneg_left square hc,
    mul_le_mul_of_nonneg_left low (mul_nonneg hb m.cast_nonneg), mul_nonneg hb m.cast_nonneg]

/-- A small probability is the squared sine of an angle that is hardly more than its square root. -/
theorem exists_angle {p s : ℝ} (nonneg : 0 ≤ p) (le : p ≤ s ^ 2) (pos : 0 < s) (small : s ≤ 1 / 256) :
    ∃ ϑ, (0 ≤ ϑ ∧ ϑ ≤ 1.0001 * s) ∧ p = sin ϑ ^ 2 := by
  have root : √p ≤ s := (sqrt_le_sqrt le).trans_eq (sqrt_sq pos.le)
  have := sqrt_nonneg p
  have := one_le_pi_div_two
  refine ⟨arcsin √p, ⟨arcsin_nonneg.mpr (sqrt_nonneg p), ?_⟩, ?_⟩
  · refine (arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩).mpr (le_trans ?_ (sin_gt_sub_cube (by positivity)).le)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le small 2) pos.le]
  · rw [sin_arcsin (by linarith) (by linarith), sq_sqrt nonneg]

end EKEX.Wave
