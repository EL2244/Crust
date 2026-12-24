import Mathlib
import Shared.LinearAlgebra.Estimates

/-! # The numbers in the search for a zero amplitude

There are `1 / u²` coins. Each starts with the amplitude `β a u`, where `a` is a lower bound on the nonzero amplitudes of the coins. The
search ends with about the amplitude `t sin (1.45 t)` on the right coin. The number `t` depends on the other coins, and lies between
`1 / √(1 + β²)` and about 1. -/

noncomputable section
namespace EKEX
open Real

theorem seek_inequality {u β b t : ℝ} (u0 : 0 ≤ u) (hu : u ≤ 1 / 16) (hβ : β ≤ 0.6592 - 1.535 * u) (β0 : 0 ≤ β) (t0 : 0 < t)
    (lower : 1 ≤ t ^ 2 * (1 + β ^ 2 - b ^ 2)) (upper : t ≤ 1.001) :
    0.7765 + 1.001 * (b * u) ^ 2 + b * u + 1.234 * (β * u) ≤ t * (1 - (1.5708 - 1.45 * t) ^ 2 / 2) := by
  have square := pow_le_pow_left₀ β0 hβ 2
  have uu := mul_le_mul_of_nonneg_left hu u0
  -- The tangent to `1 / √S` where it equals 0.8349.
  have tangent : (3 * 0.8349 - 0.8349 ^ 3 * (1 + β ^ 2 - b ^ 2)) / 2 ≤ t := le_of_mul_le_mul_left
    (by linarith [mul_nonneg (sq_nonneg (t - 0.8349)) (by linarith : 0 ≤ 2 * t + 0.8349)]) (pow_pos t0 2)
  have least : 0.8349 ≤ t := by linarith [sq_nonneg b]
  have between := mul_nonneg (sub_nonneg.2 least) (sub_nonneg.2 upper)
  have chord : 0.7807 + 1.28 * (t - 0.8349) ≤ t * (1 - (1.5708 - 1.45 * t) ^ 2 / 2) := by
    linarith [mul_nonneg between (sub_nonneg.2 least)]
  linarith [mul_le_mul_of_nonneg_right hβ u0, sq_nonneg (b - 1.357 * u), sq_nonneg u, sq_nonneg b,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 hu 2) (sq_nonneg b)]

/-- Here `S` and `Y` are the first two moments of the inverse probabilities of the coins, and `D` measures how far the search leaves its
plane. -/
theorem seek_numbers {u β a a₀ S Y : ℝ} {r : ℕ} (u0 : 0 < u) (hu : u ≤ 1 / 16) (β0 : 0 < β) (hβ : β ≤ 0.6592 - 1.535 * u) (a0 : 0 < a)
    (ha : a ≤ 1) (start : a₀ = β * a * u) (angle : 2 * r * a₀ = 1.45) (lower : 1 - a₀ ^ 2 ≤ S) (upper : S ≤ 1 + β ^ 2 - (β * a) ^ 2)
    (spread : a ^ 2 * Y ≤ a ^ 2 * S + S - (1 - a₀ ^ 2)) :
    ∃ t φ, 0 ≤ t ∧ t ^ 2 * S = 1 ∧ sin φ = a₀ * t ∧ ∀ D, 0 ≤ D → D ^ 2 = t ^ 4 * Y - 1 →
      0.7765 + a₀ * (1 + D) + r * (2 * a₀ ^ 2 * t * D) ≤ (1 - a₀ ^ 2) * t * sin (2 * r * φ) := by
  have pos : 0 < a₀ := start ▸ by positivity
  have small : a₀ ≤ 0.0412 := start ▸ (mul_le_mul (mul_le_mul (by linarith : β ≤ 0.6592) ha a0.le (by norm_num)) hu u0.le
    (by norm_num)).trans (by norm_num)
  have tiny := pow_le_pow_left₀ pos.le small 2
  have S0 : 0 < S := by linarith
  obtain ⟨t, t0, ht⟩ : ∃ t, 0 < t ∧ t ^ 2 * S = 1 := ⟨(√S)⁻¹, by positivity, by rw [inv_pow, sq_sqrt S0.le, inv_mul_cancel₀ S0.ne']⟩
  have square : t ^ 2 ≤ 1.002 := by linarith [mul_le_mul_of_nonneg_left (by linarith : 0.9983 ≤ S) (sq_nonneg t)]
  have top : t ≤ 1.001 := by linarith [sq_nonneg (t - 1)]
  have step : a₀ * t ≤ a₀ * 1.001 := mul_le_mul_of_nonneg_left top pos.le
  have step0 := mul_pos pos t0
  have sine : sin (arcsin (a₀ * t)) = a₀ * t := sin_arcsin (by linarith) (by linarith)
  refine ⟨t, _, t0.le, ht, sine, fun D D0 hD => ?_⟩
  -- The angle of the whole search lies between `1.45 t` and a right angle.
  have above := sine.ge.trans (sin_le (arcsin_nonneg.2 step0.le))
  have below : arcsin (a₀ * t) ≤ 1.08 * a₀ := (arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], by linarith [pi_gt_d4]⟩).2 (by
    linarith [sin_gt_sub_cube (x := 1.08 * a₀) (by linarith), mul_le_mul_of_nonneg_left tiny pos.le])
  have turned : 1 - (1.5708 - 1.45 * t) ^ 2 / 2 ≤ sin (2 * r * arcsin (a₀ * t)) := by
    have r0 := Nat.cast_nonneg (α := ℝ) r
    have : (π / 2 - 2 * r * arcsin (a₀ * t)) ^ 2 ≤ (1.5708 - 1.45 * t) ^ 2 := pow_le_pow_left₀
      (by linarith [mul_le_mul_of_nonneg_left below r0, pi_gt_d4])
      (by rw [← angle]; linarith [mul_le_mul_of_nonneg_left above r0, pi_lt_d4]) 2
    rw [← cos_pi_div_two_sub]
    exact le_trans (by linarith) one_sub_sq_div_two_le_cos
  have leaves : a * D ≤ 0.503 := by
    have fourth : t ^ 4 * S = t ^ 2 := by linear_combination t ^ 2 * ht
    have t4 : 0 ≤ t ^ 4 := by positivity
    have : (a * D) ^ 2 ≤ a ^ 2 * (t ^ 2 - 1) + t ^ 2 - t ^ 4 * (1 - a₀ ^ 2) := by
      rw [mul_pow, hD, ← fourth]; linarith [mul_le_mul_of_nonneg_left spread t4]
    linarith [sq_nonneg (a * D - 0.503), mul_le_mul_of_nonneg_left square (sq_nonneg a), pow_le_pow_left₀ a0.le ha 2,
      mul_le_mul_of_nonneg_left tiny t4, sq_nonneg (t ^ 2 - 0.5008)]
  have error : a₀ * D + r * (2 * a₀ ^ 2 * t * D) ≤ 1.234 * (β * u) :=
    calc _ = a * D * (1 + 1.45 * t) * (β * u) := by rw [← angle, start]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul leaves top t0.le (by norm_num)]) (by positivity)
  have main := seek_inequality (b := β * a) u0.le hu hβ β0.le t0 (ht.ge.trans (mul_le_mul_of_nonneg_left upper (sq_nonneg t))) top
  rw [← start] at main
  linarith [mul_le_mul_of_nonneg_left turned t0.le,
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right t0.le (sin_le_one (2 * r * arcsin (a₀ * t)))).trans top) (sq_nonneg a₀)]

/-- The two moments. Coin `c` has the weight `s c ^ 2` and the probability `x c`, and `z c = s c / x c` for all but the right coin `l`. -/
theorem seek_moments {C : Type} [Fintype C] [DecidableEq C] {s x z : C → ℝ} {idle l : C} {a : ℝ} (unit : ∑ c, s c ^ 2 = 1) (ne : idle ≠ l)
    (sure : x idle = 1) (right : z l = 0) (others : ∀ c ≠ l, s c = x c * z c ∧ a ^ 2 ≤ x c ∧ x c ≤ 1) :
    1 - s l ^ 2 ≤ ∑ c, s c * z c ∧ a ^ 2 * ∑ c, s c * z c ≤ 1 - (1 - a ^ 2) * s idle ^ 2 ∧
      1 - s l ^ 2 ≤ (a ^ 2 + 1) * ∑ c, s c * z c - a ^ 2 * ∑ c, z c * z c := by
  have except (d : C) (v : ℝ) : 1 - v = ∑ c, (s c ^ 2 - if c = d then v else 0) := by simp [Finset.sum_sub_distrib, unit]
  rw [except l (s l ^ 2), except idle (_ * _), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_le_sum fun c _ => ?_, Finset.sum_le_sum fun c _ => ?_, Finset.sum_le_sum fun c _ => ?_⟩
  all_goals
    rcases eq_or_ne c l with rfl | other
    · simp [right, ne.symm, sq_nonneg]
    obtain ⟨ratio, lower, upper⟩ := others c other
    have x0 := (sq_nonneg a).trans lower
  · rw [ite_eq_right other, ratio]; linarith [mul_nonneg (mul_nonneg x0 (sub_nonneg.2 upper)) (sq_nonneg (z c))]
  · split_ifs with same
    · subst same; rw [ratio, sure]; linarith
    · rw [ratio]; linarith [mul_nonneg (mul_nonneg x0 (sub_nonneg.2 lower)) (sq_nonneg (z c))]
  · rw [ite_eq_right other, ratio]; linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 lower) (sub_nonneg.2 upper)) (sq_nonneg (z c))]

end EKEX
