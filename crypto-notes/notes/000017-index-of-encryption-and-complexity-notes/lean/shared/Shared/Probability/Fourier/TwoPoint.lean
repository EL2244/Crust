import Shared.LinearAlgebra.MeanValue

/-! # Bonami's two-point inequality -/

noncomputable section

namespace Real

variable {p t : ℝ}

private theorem first_derivative (p1 : 1 ≤ p) (p2 : p ≤ 2) (t0 : 0 ≤ t) (t1 : t < 1) :
    2 * (p - 1) * t ≤ (1 + t) ^ (p - 1) - (1 - t) ^ (p - 1) := by
  refine le_of_hasDerivAt_le (f := fun t => 2 * (p - 1) * t) (g := fun t => (1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))
    (f' := fun _ => (p - 1) * 2) (g' := fun t => (p - 1) * ((1 + t) ^ (p - 1 - 1) + (1 - t) ^ (p - 1 - 1))) t0
    (fun x _ => ?_) (fun x hx => ?_) (by simp) fun x hx => ?_
  · differentiate
    ring
  · have a : 0 < 1 + x := by linarith [hx.1]
    have b : 0 < 1 - x := by linarith [hx.2]
    differentiate
    ring
  · have a : 0 < 1 + x := by linarith [hx.1]
    have b : 0 < 1 - x := by linarith [hx.2]
    have tangent {y : ℝ} (h : 0 < y) : 1 + (y - 1) * (p - 1 - 1) ≤ y ^ (p - 1 - 1) := by
      rw [rpow_def_of_pos h]
      linarith [add_one_le_exp (log y * (p - 1 - 1)),
        mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos h) (by linarith : p - 1 - 1 ≤ 0)]
    exact mul_le_mul_of_nonneg_left (by linarith [tangent a, tangent b]) (sub_nonneg.2 p1)

private theorem second_order (p1 : 1 ≤ p) (p2 : p ≤ 2) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    2 + p * (p - 1) * t ^ 2 ≤ (1 + t) ^ p + (1 - t) ^ p := by
  have inside {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) : 2 + p * (p - 1) * t ^ 2 ≤ (1 + t) ^ p + (1 - t) ^ p := by
    rw [sq]
    refine le_of_hasDerivAt_le (f := fun t => 2 + p * (p - 1) * (t * t)) (g := fun t => (1 + t) ^ p + (1 - t) ^ p)
      (f' := fun t => p * (2 * (p - 1) * t)) (g' := fun t => p * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) t0
      (fun x _ => ?_) (fun x hx => ?_) (by norm_num)
      fun x hx => mul_le_mul_of_nonneg_left (first_derivative p1 p2 hx.1.le (hx.2.trans t1)) (by linarith)
    · differentiate
      ring
    · have a : 0 < 1 + x := by linarith [hx.1]
      have b : 0 < 1 - x := by linarith [hx.2]
      differentiate
      ring
  rcases t1.lt_or_eq with lt | rfl
  · exact inside t0 lt
  have near {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) : 2 + p * (p - 1) ≤ (1 + 1) ^ p + 5 * ε := by
    have h := inside (t := 1 - ε) (by linarith) (by linarith)
    rw [sub_sub_cancel] at h
    have up : (1 + (1 - ε)) ^ p ≤ (1 + 1 : ℝ) ^ p := rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have c0 : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
    have c2 : p * (p - 1) ≤ 2 * 1 := mul_le_mul p2 (by linarith) (by linarith) (by norm_num)
    linarith [rpow_le_self_of_le_one ε0.le ε1 p1, mul_nonneg c0 (sq_nonneg ε), mul_le_mul_of_nonneg_right c2 ε0.le]
  rw [sub_self, zero_rpow (by linarith : 0 < p).ne', add_zero, one_pow, mul_one]
  by_contra! gap
  obtain ⟨ε, ε0, small⟩ := exists_between (lt_min one_pos (div_pos (sub_pos.2 gap) (by norm_num : (0 : ℝ) < 6)))
  simp only [lt_min_iff, one_add_one_eq_two] at small near
  linarith [near ε0 small.1.le, small.2]

/-- The two-point inequality, for `1 ≤ p ≤ 2`. -/
theorem two_point_inequality (p1 : 1 ≤ p) (p2 : p ≤ 2) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((u + v) / 2) ^ 2 + (p - 1) * ((u - v) / 2) ^ 2 ≤ (((u ^ p + v ^ p) / 2) ^ p⁻¹) ^ 2 := by
  wlog le : v ≤ u generalizing u v
  · have h := this hv hu (not_le.1 le).le
    rw [add_comm (v ^ p)] at h
    linarith
  obtain ⟨m, t, m0, t0, t1, rfl, rfl⟩ : ∃ m t : ℝ, 0 ≤ m ∧ 0 ≤ t ∧ t ≤ 1 ∧ u = m * (1 + t) ∧ v = m * (1 - t) := by
    rcases (add_nonneg hu hv).eq_or_lt with zero | pos
    · exact ⟨0, 0, le_rfl, le_rfl, zero_le_one, by linarith, by linarith⟩
    have e := div_mul_cancel₀ (u - v) pos.ne'
    exact ⟨(u + v) / 2, (u - v) / (u + v), by linarith, div_nonneg (sub_nonneg.2 le) pos.le,
      (div_le_one pos).2 (by linarith), by linear_combination (-1 / 2) * e, by linear_combination (1 / 2) * e⟩
  have p0 : 0 < p := by linarith
  have s0 : 0 ≤ p * (p - 1) * t ^ 2 := mul_nonneg (mul_nonneg p0.le (sub_nonneg.2 p1)) (sq_nonneg t)
  have mean := second_order p1 p2 t0 t1
  have mean0 : 0 ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 := by linarith
  have key : 1 + (p - 1) * t ^ 2 ≤ ((((1 + t) ^ p + (1 - t) ^ p) / 2) ^ p⁻¹) ^ 2 := calc
    _ = 1 + p⁻¹ * 2 * (p * (p - 1) * t ^ 2 / 2) := by field_simp
    _ ≤ (1 + p * (p - 1) * t ^ 2 / 2) ^ (p⁻¹ * 2) :=
      one_add_mul_self_le_rpow_one_add (by linarith) (by rw [inv_mul_eq_div]; exact (one_le_div p0).2 p2)
    _ ≤ (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (p⁻¹ * 2) := rpow_le_rpow (by linarith) (by linarith) (by positivity)
    _ = _ := by rw [rpow_mul mean0, rpow_two]
  rw [mul_rpow m0 (by linarith), mul_rpow m0 (by linarith), ← mul_add (m ^ p), mul_div_assoc (m ^ p),
    mul_rpow (rpow_nonneg m0 p) mean0, ← rpow_mul m0, mul_inv_cancel₀ p0.ne', rpow_one]
  linarith [mul_le_mul_of_nonneg_left key (sq_nonneg m)]

end Real
