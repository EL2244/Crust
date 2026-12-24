import DelsarteLimit.Curve.Elliptic

/-! # Power series for the elliptic integrals

We expand `1 / Δ` by the binomial theorem and integrate term by term. The remainder is explicit, so the series gives
rational bounds at a rational modulus. The two main theorems do not depend on this file. -/

open Set Real MeasureTheory

namespace DelsarteLimit

/-- The coefficients of `1 / √(1 - u)`, which are `1`, `1/2`, `3/8`, `5/16` and so on. -/
def wallis : ℕ → ℚ
  | 0 => 1
  | n + 1 => wallis n * (2 * n + 1) / (2 * n + 2)

/-- The mean of `sin^(2j) θ / Δ`. The first two of these give `K`, `E`, `α` and `β`. -/
noncomputable def sineMoment (j : ℕ) (k : ℝ) : ℝ := ∫ θ, sin θ ^ (2 * j) / Δ k θ ∂angle

variable {k u : ℝ}

theorem wallis_succ (n : ℕ) : (wallis (n + 1) : ℝ) = wallis n * (2 * n + 1) / (2 * n + 2) := by
  rw [wallis]
  push_cast
  rfl

theorem wallis_pos (n : ℕ) : (0 : ℝ) < wallis n := by
  induction n with
  | zero => simp [wallis]
  | succ n ih => rw [wallis_succ]; positivity

/-- Wallis's integrals. -/
theorem mean_sin_pow (n : ℕ) : ∫ θ, sin θ ^ (2 * n) ∂angle = wallis n := by
  induction n with
  | zero => simp [wallis]
  | succ n ih =>
    rw [wallis_succ, ← ih, mean_eq, mean_eq, mul_add_one 2 n, integral_sin_pow]
    simp [field]

/-- The binomial series, with its remainder. -/
theorem inv_sqrt_sub_series_mem (N : ℕ) (hu : u ∈ Ico 0 1) :
    1 / √(1 - u) - ∑ n ∈ Finset.range (N + 1), wallis n * u ^ n ∈ Icc 0 (wallis (N + 1) * u ^ (N + 1) / (1 - u)) := by
  -- Multiply the partial sum by `√(1 - u)`. The derivative of the product telescopes.
  have telescopes (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivAt (fun v : ℝ => (∑ n ∈ Finset.range (N + 1), wallis n * v ^ n) * √(1 - v))
        (-((N + 1) * wallis (N + 1) * v ^ N / √(1 - v))) v := by
    have pos : 0 < 1 - v := by linarith [hv.2, hu.2]
    have root : HasDerivAt (fun v => √(1 - v)) (-1 / (2 * √(1 - v))) v := by differentiate; ring
    have square := sq_sqrt pos.le
    have ne := (sqrt_pos.2 pos).ne'
    induction N with
    | zero => simpa [wallis] using root.congr_deriv (f' := _) (show _ = -(2⁻¹ / √(1 - v)) by ring)
    | succ N ih =>
      simp only [Finset.sum_range_succ _ (N + 1), add_mul _ _ √_]
      refine (ih.fun_add (((hasDerivAt_pow (N + 1) v).const_mul _).fun_mul root)).congr_deriv ?_
      rw [wallis_succ (N + 1), Nat.add_sub_cancel, pow_succ v]
      generalize (wallis (N + 1) : ℝ) = a, v ^ N = p, √(1 - v) = s at *
      obtain rfl : v = 1 - s ^ 2 := by linarith
      push_cast
      field_simp
      ring
  have start : (∑ n ∈ Finset.range (N + 1), wallis n * (0 : ℝ) ^ n) * √(1 - 0) = 1 := by
    simp [Finset.sum_range_succ', wallis]
  have ha := wallis_pos (N + 1)
  generalize (wallis (N + 1) : ℝ) = a at *
  have upper := ge_of_hasDerivAt_nonpos hu.1 telescopes fun v hv => neg_nonpos.2 (by have := hv.1; positivity)
  have lower := le_of_hasDerivAt_le (f := fun v => 1 - a * v ^ (N + 1) / √(1 - v))
    (f' := fun v => -((N + 1) * a * v ^ N / √(1 - v)) - a * v ^ (N + 1) / (2 * √(1 - v) ^ 3)) hu.1
    (fun v hv => by
      have pos : 0 < 1 - v := by linarith [hv.2, hu.2]
      have := sqrt_pos.2 pos
      differentiate
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring)
    telescopes (by rw [start]; simp) fun v hv => sub_le_self _ (by have := hv.1; positivity)
  have pos := sqrt_pos.2 (sub_pos.2 hu.2)
  rw [start, ← le_div_iff₀ pos] at upper
  rw [← div_le_iff₀ pos, sub_div, div_div, mul_self_sqrt (sub_pos.2 hu.2).le] at lower
  exact ⟨by linarith, by linarith⟩

/-- The power series of a moment, with its remainder. -/
theorem sineMoment_sub_series_mem (j N : ℕ) (hk : k ∈ Ico 0 1) :
    sineMoment j k - ∑ n ∈ Finset.range (N + 1), wallis n * (k ^ 2) ^ n * wallis (n + j) ∈
      Icc 0 (wallis (N + 1) * (k ^ 2) ^ (N + 1) / (1 - k ^ 2) * wallis (N + 1 + j)) := by
  have small : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  -- The left side is the mean of the remainder of the binomial series, times `sin^(2j) θ`.
  have int := integrable_div_Δ (f := fun θ => sin θ ^ (2 * j)) hk (by fun_prop)
  have termwise : ∑ n ∈ Finset.range (N + 1), wallis n * (k ^ 2) ^ n * wallis (n + j) =
      ∫ θ, (∑ n ∈ Finset.range (N + 1), wallis n * (k ^ 2 * sin θ ^ 2) ^ n) * sin θ ^ (2 * j) ∂angle := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun _ _ => integrable_angle (by fun_prop)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mean_sin_pow (n + j), ← integral_const_mul]
    exact mean_congr fun θ _ => by ring
  have le (θ : ℝ) : k ^ 2 * sin θ ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one θ)
  have binomial (θ : ℝ) := inv_sqrt_sub_series_mem (u := k ^ 2 * sin θ ^ 2) N ⟨by positivity, (le θ).trans_lt small⟩
  have even (θ : ℝ) : 0 ≤ sin θ ^ (2 * j) := by rw [pow_mul]; positivity
  rw [termwise, sineMoment, ← integral_sub int (integrable_angle (by fun_prop)), ← mean_sin_pow (N + 1 + j),
    ← integral_const_mul]
  refine ⟨integral_nonneg fun θ => ?_,
    integral_mono (int.sub (integrable_angle (by fun_prop))) (integrable_angle (by fun_prop)) fun θ => ?_⟩ <;>
    dsimp only <;> rw [div_eq_inv_mul _ (Δ k θ), ← one_div, ← sub_mul]
  · exact mul_nonneg (binomial θ).1 (even θ)
  · have bound := (binomial θ).2.trans (div_le_div_of_nonneg_left (mul_nonneg (wallis_pos _).le (by positivity))
      (sub_pos.2 small) (sub_le_sub_left (le θ) 1))
    exact (mul_le_mul_of_nonneg_right bound (even θ)).trans_eq (by ring)

/-- Bounds on a moment, from a computation with rational numbers. -/
theorem sineMoment_mem_of_series (j N : ℕ) (k a b : ℚ) (h : 0 ≤ k ∧ k < 1 ∧
    a ≤ ∑ n ∈ Finset.range (N + 1), wallis n * (k ^ 2) ^ n * wallis (n + j) ∧
    ∑ n ∈ Finset.range (N + 1), wallis n * (k ^ 2) ^ n * wallis (n + j) +
      wallis (N + 1) * (k ^ 2) ^ (N + 1) / (1 - k ^ 2) * wallis (N + 1 + j) ≤ b) :
    a ≤ sineMoment j k ∧ sineMoment j k ≤ b := by
  obtain ⟨h₀, h₁, lower, upper⟩ := h
  have series := sineMoment_sub_series_mem (k := k) j N ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩
  replace lower := (Rat.cast_le (K := ℝ)).2 lower
  replace upper := (Rat.cast_le (K := ℝ)).2 upper
  push_cast at lower upper
  exact ⟨by linarith [series.1], by linarith [series.2]⟩

theorem alpha_eq_sineMoment (hk : k ∈ Ico 0 1) : alpha k = (1 - (sineMoment 0 k - k ^ 2 * sineMoment 1 k)) / 2 := by
  rw [alpha_eq, sineMoment, sineMoment, ← integral_const_mul,
    ← integral_sub (integrable_div_Δ hk (by fun_prop)) ((integrable_div_Δ hk (by fun_prop)).const_mul _)]
  refine congrArg (fun x => (1 - x) / 2) (mean_congr fun θ _ => ?_)
  have := Δ_pos_of_lt hk θ
  field_simp
  linear_combination Δ_sq (Ico_subset_Icc_self hk) θ

theorem beta_eq_sineMoment (hk : k ∈ Ico 0 1) : beta k = (1 - k * (sineMoment 0 k - sineMoment 1 k)) / 2 := by
  rw [beta_eq (Ico_subset_Icc_self hk), sineMoment, sineMoment,
    ← integral_sub (integrable_div_Δ hk (by fun_prop)) (integrable_div_Δ hk (by fun_prop))]
  exact congrArg (fun x => (1 - k * x) / 2) (mean_congr fun θ _ => by rw [cos_sq']; ring)

end DelsarteLimit
