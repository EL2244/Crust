import DelsarteLimit.Sheet.Weights

/-! # Light terms fall along the opposite edge

The paper's contours follow circles in the `t`-plane (Lemma 7.3). In the `q`-plane we get by with a fact about the edges
alone: along the edge of the other side, a light term decreases.

Take a point of an edge with weight `w` and frequency `θ`, and put `v = 2 w (1 - w)` and `c = cos θ`. There the other
side's pair has squared moduli proportional to `1 - v (1 - c)` and `1 - v (1 + c)`. Along the edge `v` rises and `c`
falls, and this lowers the term of relative weight `x` as long as `v c ≤ (1 - 2 x) (1 - v)`. We check that inequality on
each edge, with `x` the limiting distance of the other side. Crude bounds on `α` and `β` are enough. -/

open Set Real MeasureTheory

namespace DelsarteLimit.Construction

variable {k c m ν : ℝ}

/-- If `v` rises and `c` falls, then the height of a light term falls. -/
theorem height_falls {x v₁ v₂ c₁ c₂ : ℝ} (hx : x ∈ Icc 0 1) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) (hc₂ : 0 ≤ c₂)
    (hc : c₂ ≤ c₁) (hc₁ : c₁ ≤ 1) (pos₁ : 0 < 1 - v₁ * (1 + c₁)) (pos₂ : 0 < 1 - v₂ * (1 + c₂))
    (light : v₁ * c₁ ≤ (1 - 2 * x) * (1 - v₁)) :
    (1 - x) * log (1 - v₂ * (1 - c₂)) + x * log (1 - v₂ * (1 + c₂)) ≤
      (1 - x) * log (1 - v₁ * (1 - c₁)) + x * log (1 - v₁ * (1 + c₁)) := by
  -- The logarithm lies below its tangents.
  have tangent {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ a + δ) : log b ≤ log a + δ / a := by
    have := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne', div_sub_one ha.ne'] at this
    linarith [div_le_div_of_nonneg_right (show b - a ≤ δ by linarith) ha.le]
  have first : 0 < 1 - v₁ * (1 - c₁) := by linarith [mul_nonneg hv₁ (hc₂.trans hc)]
  have second : 0 < 1 - v₂ * (1 - c₂) := by linarith [mul_nonneg (hv₁.trans hv) hc₂]
  -- The first modulus loses at least `v₁ (c₁ - c₂)`, and the second gains at most as much.
  have h₀ := tangent (δ := -(v₁ * (c₁ - c₂))) first second
    (by linarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 (hc.trans hc₁))])
  have h₁ := tangent (δ := v₁ * (c₁ - c₂)) pos₁ pos₂ (by linarith [mul_nonneg (sub_nonneg.2 hv) hc₂])
  -- For a light term the loss counts for more than the gain.
  have key : x / (1 - v₁ * (1 + c₁)) ≤ (1 - x) / (1 - v₁ * (1 - c₁)) := by
    rw [div_le_div_iff₀ pos₁ first]
    linarith
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hv₁ (sub_nonneg.2 hc))
  have h₀ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hx.2)
  have h₁ := mul_le_mul_of_nonneg_left h₁ hx.1
  generalize 1 - v₁ * (1 + c₁) = B, 1 - v₁ * (1 - c₁) = A at this h₀ h₁
  simp only [div_eq_mul_inv] at this h₀ h₁
  linarith

/-- `b ≤ 2 k / π`, rounded. -/
theorem one_sub_two_beta_le (hk : k ∈ Ioc 0 1) : 1 - 2 * beta k ≤ 13 / 20 * k := by
  have hk' := Ioc_subset_Icc_self hk
  have le := integral_mono_ae (integrable_density hk') (integrable_angle continuous_cos)
    (ae_acute.mono fun _ => density_le hk')
  have : 2 / π ≤ 13 / 20 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d2]
  rw [mean_cos] at le
  rw [beta_eq hk']
  linarith [mul_le_mul_of_nonneg_left (le.trans this) hk.1.le]

/-- A bound on `J` by the first two moments, from `ν / (d + ν) ≤ 1 - d / 2`. -/
private theorem mul_J_le (hk : k ∈ Ioc 0 1) (hν : ν ∈ Icc 0 1) :
    2 * ν * J k ν ≤ k * (1 - 2 * beta k) - k ^ 2 / 4 := by
  have : ∫ d, ν * (d + ν)⁻¹ ∂law k ≤ ∫ d, 1 - d / 2 ∂law k := by
    refine integral_mono_ae ((integrable_inv_add hk hν.1).const_mul ν) (integrable_law hk (by fun_prop)) ?_
    filter_upwards [ae_law hk] with d hd
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [hd.1, hν.1])]
    nlinarith [hd.1, hd.2, hν.2]
  rw [integral_sub (integrable_law hk (by fun_prop)) (integrable_law hk (by fun_prop)), integral_const_mul,
    integral_div, average_const hk, average_id hk] at this
  rw [J]
  linarith

/-- The inequality on the inner edge, where `w = J` and `x = β`. -/
theorem falls_on_inner (hk : k ∈ Ioc 0 1) (hc : 0 ≤ c) (hν : ν ∈ Icc (k * c) 1) :
    2 * J k ν * (1 - J k ν) * c ≤ (1 - 2 * beta k) * (1 - 2 * J k ν * (1 - J k ν)) := by
  have nonneg : 0 ≤ ν := (mul_nonneg hk.1.le hc).trans hν.1
  have b : 0 < 1 - 2 * beta k := S_self hk ▸ S_pos hk hk.1
  have small : 2 * J k ν * c ≤ 3 / 4 * (1 - 2 * beta k) := by
    refine le_of_mul_le_mul_left ?_ hk.1
    linarith [mul_J_le hk ⟨nonneg, hν.2⟩, mul_le_mul_of_nonneg_right hν.1 (J_pos hk nonneg).le,
      mul_le_mul_of_nonneg_left (one_sub_two_beta_le hk) hk.1.le, sq_nonneg k]
  have half := J_le_half hk nonneg
  linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ 1 - J k ν by linarith),
    mul_nonneg b.le (sq_nonneg (J k ν - 5 / 16))]

theorem alpha_le (hk : k ∈ Ioc 0 1) : alpha k ≤ k ^ 2 / 5 := by
  have := mul_J_le hk (ν := 1) ⟨zero_le_one, le_rfl⟩
  rw [J_one hk] at this
  linarith [mul_le_mul_of_nonneg_left (one_sub_two_beta_le hk) hk.1.le]

/-- The inequality on the outer edge, where `w = (1 - S) / 2` and `x = α`. -/
theorem falls_on_outer (hk : k ∈ Ioc 0 1) (hm : 0 ≤ m) (hc : c ∈ Icc 0 1) (h : c ^ 2 = 1 - k ^ 2 + m ^ 2) :
    (1 - S k m ^ 2) * c ≤ (1 - 2 * alpha k) * (1 + S k m ^ 2) := by
  obtain ⟨c₀, c₁⟩ := hc
  have pos : 0 < (1 + c) ^ 2 := by positivity
  have large : c ^ 2 - 1 + k ^ 2 ≤ S k m ^ 2 * (1 + c) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (le_S hk hm c₀ h) 2
    rw [div_pow, div_le_iff₀ pos] at this
    linarith
  have k₁ : k ^ 2 ≤ 1 := pow_le_one₀ hk.1.le hk.2
  -- With this bound on `S` and with `α ≤ k² / 5`, what remains is a polynomial inequality in `k` and `c`.
  have : (1 - S k m ^ 2) * c ≤ (1 - 2 / 5 * k ^ 2) * (1 + S k m ^ 2) := by
    refine le_of_mul_le_mul_right ?_ pos
    have : 0 ≤ 5 - 2 * k ^ 2 + c - 4 * c ^ 2 := by nlinarith only [c₀, c₁, k₁]
    linarith [mul_le_mul_of_nonneg_left large (show 0 ≤ 1 - 2 / 5 * k ^ 2 + c by linarith),
      mul_nonneg (sq_nonneg k) this]
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith [alpha_le hk]) (by positivity))

end DelsarteLimit.Construction
