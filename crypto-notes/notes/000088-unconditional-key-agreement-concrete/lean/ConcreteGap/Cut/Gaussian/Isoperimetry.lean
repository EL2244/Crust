import ConcreteGap.Cut.Gaussian.Translation
import ConcreteGap.Cut.Gaussian.ShortStep

/-!
# The Gaussian isoperimetric inequality

The points within distance `u` of a set of measure `Φ a` have measure at least `Φ (a + u)` (Sudakov and Tsirelson; Borell).
Blur the two sets into functions `Φ ∘ F` and `Φ ∘ (F + u/√s)`, where `F` has slope `1/√s`, and let both flow on the scale `Φ`. In
each short step the distance between them shrinks no faster than it would for two half-spaces.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix Filter Topology

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {B a s u : ℝ}

theorem flow_eq_flow_one (g : ℝ → ℝ) (t : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    flow g t F x = flow g 1 (fun z => F (x + √t • z)) 0 := by simp [flow]

/-- After `n` steps of length `δ`, the two functions are as far apart as two linear ones, but for `n` errors of order `δ √δ`. -/
theorem exists_gap_after_steps (hF : Bounded B F) (slope : HasSlope (√s)⁻¹ F) (hs : 0 < s) (u0 : 0 ≤ u) :
    ∃ C, ∀ δ, 0 ≤ δ → δ ≤ s → ∀ (n : ℕ) x, flow normalCDF (n * δ) F x + (u / √(s + n * δ) - n * (C * √(δ / s) ^ 3)) ≤
      flow normalCDF (n * δ) (fun x => F x + u / √s) x := by
  have hG := hF.add_const (u / √s)
  obtain ⟨C, C0, step⟩ := exists_short_step ι (B + |u / √s|)
  refine ⟨C, fun δ δ0 short n => ?_⟩
  induction n with
  | zero => simp [flow_zero (g := normalCDF) hF, flow_zero (g := normalCDF) hG]
  | succ n ih =>
    intro x
    have t0 : 0 ≤ n * δ := by positivity
    have e0 : 0 ≤ n * (C * √(δ / s) ^ 3) := by positivity
    rw [show (n + 1 : ℕ) * δ = δ + n * δ by push_cast; ring, ← flow_flow hF δ0 t0, ← flow_flow hG δ0 t0,
      Nat.cast_succ, add_one_mul]
    generalize n * δ = t at ih t0 ⊢
    generalize n * (C * √(δ / s) ^ 3) = e at ih e0 ⊢
    have total : 0 < s + t := by linarith
    have bounded := bounded_flow normalCDF hF t
    -- `w` is the present distance.
    obtain ⟨w, w0, lower, upper, apart⟩ : ∃ w, 0 ≤ w ∧ u / √(s + t) - e ≤ w ∧ w ≤ u / √s ∧
        ∀ x, flow normalCDF t F x + w ≤ flow normalCDF t (fun x => F x + u / √s) x := by
      have : u / √(s + t) ≤ u / √s := div_le_div_of_nonneg_left u0 (sqrt_pos.2 hs) (sqrt_le_sqrt (by linarith))
      rcases le_total 0 (u / √(s + t) - e) with pos | neg
      · exact ⟨_, pos, le_rfl, by linarith, ih⟩
      · exact ⟨0, le_rfl, neg, by positivity, fun x =>
          (add_zero _).trans_le (flow_mono hF hG (fun _ => le_add_of_nonneg_right (by positivity)) t x)⟩
    have flat := (slope.after_flow hF hs t0).near δ x
    rw [← div_eq_mul_inv, ← sqrt_div δ0] at flat
    have small : √(δ / (s + t)) ≤ √(δ / s) := sqrt_le_sqrt (div_le_div_of_nonneg_left δ0 hs (by linarith))
    have one := step _ _ w ((bounded.near δ x).mono (by linarith [abs_nonneg (u / √s)])) flat (sqrt_nonneg _)
      (small.trans (sqrt_le_iff.2 ⟨zero_le_one, by rwa [one_pow, div_le_one hs]⟩)) w0
      (by linarith [hF.nonneg, le_abs_self (u / √s)])
    rw [← flow_eq_flow_one, ← flow_eq_flow_one _ δ fun y => flow normalCDF t F y + w, sq_sqrt (by positivity)] at one
    have ratio : u / √(s + (δ + t)) - e ≤ w / √(1 + δ / (s + t)) := by
      have root : 1 ≤ √(1 + δ / (s + t)) := one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
      rw [show s + (δ + t) = (s + t) * (1 + δ / (s + t)) by field_simp; ring, sqrt_mul total.le, ← div_div]
      linarith [div_le_div_of_nonneg_right lower (zero_le_one.trans root), div_le_self e0 root,
        sub_div (u / √(s + t)) e √(1 + δ / (s + t))]
    linarith [flow_mono (g := normalCDF) (bounded.add_const w) (bounded_flow normalCDF hG t) apart δ x,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) small 3) C0]

/-- The inequality for blurred sets. -/
theorem flow_add_le (hF : Bounded B F) (slope : HasSlope (√s)⁻¹ F) (hs : 0 < s) (u0 : 0 ≤ u) :
    flow normalCDF 1 F 0 + u / √(s + 1) ≤ flow normalCDF 1 (fun x => F x + u / √s) 0 := by
  obtain ⟨C, steps⟩ := exists_gap_after_steps hF slope hs u0
  have error : Continuous fun δ : ℝ => C / s * √(δ / s) := by fun_prop
  have limit := (error.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [zero_div, sqrt_zero, mul_zero] at limit
  refine sub_nonpos.1 (ge_of_tendsto limit ?_)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat 1).eventually_lt_const hs, eventually_gt_atTop 0] with n short n0
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have := steps (1 / n) (by positivity) short.le n 0
  rw [mul_one_div_cancel n0.ne', pow_succ, sq_sqrt (by positivity),
    show ∀ r : ℝ, n * (C * (1 / n / s * r)) = C / s * r from fun r => by field_simp] at this
  rw [Function.comp_apply]
  linarith

/-- Blur the boundary over a width `σ`, and let `σ` tend to zero. The number `K` says how many widths are given away. -/
theorem le_measure_add_tail (hF : Bounded B F) (slope : HasSlope 1 F) (u0 : 0 < u) {K : ℝ} (K0 : 0 < K)
    (large : normalCDF a ≤ (stdGaussian ι).real {x | 0 ≤ F x} * normalCDF K) :
    normalCDF (a + u) ≤ (stdGaussian ι).real {x | -u < F x} + normalCDF (-K) := by
  have mF := hF.measurable
  have continuous : Continuous fun σ : ℝ => normalCDF (a + (u - 2 * K * σ) / √(σ ^ 2 + 1)) :=
    continuous_normalCDF.comp (continuous_const.add (.div (by fun_prop) (by fun_prop) fun σ => (sqrt_pos.2 (by positivity)).ne'))
  refine le_trans (by simp) (le_at_zero (g := fun _ => _) continuous.continuousAt continuousAt_const
    (ε := u / (2 * K)) (by positivity) fun σ σ0 small => ?_)
  rw [lt_div_iff₀ (by positivity)] at small
  have hG := (hF.const_mul σ⁻¹).add_const K
  have blurred := flow_add_le (s := σ ^ 2) (u := u - 2 * K * σ) hG (fun x y => by
    rw [sqrt_sq σ0.le]; linarith [mul_le_mul_of_nonneg_left (slope x y) (inv_pos.2 σ0).le]) (by positivity) (by linarith)
  rw [sqrt_sq σ0.le] at blurred
  have inner : a ≤ flow normalCDF 1 (fun x => σ⁻¹ * F x + K) 0 := by
    rw [← normalCDF_strictMono.le_iff_le, apply_flow_one (g := normalCDF) hG]
    rw [← integral_ite_one (by measurable_set), ← integral_mul_const] at large
    refine large.trans (integral_mono (by integrable_by_growth) (hG.scale normalCDF).integrable fun x => ?_)
    split_ifs with inside
    · exact (one_mul _).trans_le (normalCDF_mono (le_add_of_nonneg_left (by positivity)))
    · exact (zero_mul _).trans_le (normalCDF_nonneg _)
  refine (normalCDF_mono ((add_le_add inner le_rfl).trans blurred)).trans ?_
  rw [apply_flow_one (g := normalCDF) (hG.add_const _), ← integral_ite_one (by measurable_set),
    ← integral_add_const (B := 1) ⟨by fun_prop, fun x => by split_ifs <;> simp⟩]
  refine integral_mono ((hG.add_const _).scale normalCDF).integrable (by integrable_by_growth) fun x => ?_
  split_ifs with inside
  · exact (normalCDF_le_one _).trans (le_add_of_nonneg_right (normalCDF_nonneg _))
  · refine (normalCDF_mono ?_).trans (zero_add _).ge
    rw [show σ⁻¹ * F x + K + (u - 2 * K * σ) / σ = (F x + u) / σ - K by field_simp; ring]
    linarith [div_nonpos_of_nonpos_of_nonneg (show F x + u ≤ 0 by linarith) σ0.le]

/-- The inequality for the level sets of a Lipschitz function. -/
theorem le_measure_of_slope (hF : Bounded B F) (slope : HasSlope 1 F) (u0 : 0 < u)
    (large : normalCDF a ≤ (stdGaussian ι).real {x | 0 ≤ F x}) :
    normalCDF (a + u) ≤ (stdGaussian ι).real {x | -u < F x} := by
  have continuous : Continuous fun η : ℝ => normalCDF (a - η + u) := continuous_normalCDF.comp (by fun_prop)
  refine le_trans (by simp) (le_at_zero (g := fun _ => _) continuous.continuousAt continuousAt_const one_pos fun η η0 _ => ?_)
  have limit := tendsto_one_sub_normalCDF.const_add ((stdGaussian ι).real {x | -u < F x})
  rw [add_zero] at limit
  refine ge_of_tendsto limit ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_normalCDF_atTop.const_mul _).eventually_const_lt
    (((normalCDF_strictMono (sub_lt_self a η0)).trans_le large).trans_eq (mul_one _).symm)] with K K0 hK
  rw [← normalCDF_neg]
  exact le_measure_add_tail hF slope u0 K0 hK.le

/-- **The Gaussian isoperimetric inequality.** If `D'` contains all points within distance `u` of `D`, and `D` has measure
at least `Φ a`, then `D'` has measure at least `Φ (a + u)`. -/
theorem isoperimetry {D D' : Set (ι → ℝ)} (u0 : 0 ≤ u) (contains : ∀ x ∈ D, ∀ y, l2Norm (y - x) ≤ u → y ∈ D')
    (large : normalCDF a ≤ (stdGaussian ι).real D) : normalCDF (a + u) ≤ (stdGaussian ι).real D' := by
  rcases u0.eq_or_lt with rfl | pos
  · rw [add_zero]
    exact large.trans (measureReal_mono fun x hx => contains x hx x (by simp))
  have nonempty : D.Nonempty := nonempty_of_measureReal_ne_zero ((normalCDF_pos a).trans_le large).ne'
  let distance (y : ι → ℝ) : ℝ := Metric.infDist (WithLp.toLp 2 y) (WithLp.toLp 2 '' D)
  have euclidean (x y : ι → ℝ) : dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) = l2Norm (y - x) := by
    rw [l2Norm_eq_norm_toLp, dist_eq_norm, WithLp.toLp_sub]
  have slope : HasSlope 1 fun y => -min (distance y) u := fun y h => by
    have : distance y ≤ distance (y + h) + l2Norm h := Metric.infDist_le_infDist_add_dist.trans_eq (by
      rw [euclidean (y + h) y, sub_add_cancel_left, l2Norm_neg])
    rcases min_choice (distance (y + h)) u with e | e <;>
      linarith [min_le_left (distance y) u, min_le_right (distance y) u, l2Norm_nonneg h]
  have bounded : Bounded u fun y => -min (distance y) u := ⟨slope.continuous.measurable, fun y => by
    rw [abs_neg, abs_of_nonneg (le_min Metric.infDist_nonneg u0)]; exact min_le_right _ _⟩
  refine (le_measure_of_slope bounded slope pos (large.trans (measureReal_mono fun x hx => ?_))).trans
    (measureReal_mono fun y hy => ?_)
  · exact neg_nonneg.2 ((min_le_left _ _).trans (Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hx)).le)
  · obtain ⟨_, ⟨x, hx, rfl⟩, near⟩ := (Metric.infDist_lt_iff (nonempty.image _)).1 (show distance y < u by simpa using hy)
    exact contains x hx y (euclidean x y ▸ near.le)

end ConcreteGap.Gaussian
