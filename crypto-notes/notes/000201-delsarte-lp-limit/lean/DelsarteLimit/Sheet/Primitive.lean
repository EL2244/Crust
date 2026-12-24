import DelsarteLimit.Sheet.BoundaryValues
import DelsarteLimit.Sheet.RealGradient
import Shared.ComplexAnalysis.Goursat

/-! # The primitive `φ`, and how it meets the ceilings (Lemma 7.2)

We integrate the boundary values of `φ'`. Since `J` is real on the circle, `Re φ` is constant there. Since `S` is real
on the slit, `Re φ` equals `log |1 + q|` there. On the cut it falls below that ceiling, and `Im φ` is constant. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit.Construction

/-- The primitive of `φ'` that vanishes at `0`. -/
def φ (k : ℝ) : ℂ → ℂ := segmentIntegral (φ' k) 0

variable {k σ s : ℝ} {q : ℂ}

/-- The strip `|Im z| < 1` to the right of two rays, which leave a point just left of `0` almost vertically. -/
def wedge (ε : ℝ) : Set ℂ := {z | z.im < 1 ∧ -z.im < 1 ∧ ε * z.im - z.re < ε * ε ∧ -(ε * z.im) - z.re < ε * ε}

private theorem isOpen_wedge (ε : ℝ) : IsOpen (wedge ε) := by
  unfold wedge
  refine .and ?_ (.and ?_ (.and ?_ ?_)) <;> exact isOpen_lt (by fun_prop) continuous_const

private theorem convex_wedge (ε : ℝ) : Convex ℝ (wedge ε) := by
  simp only [wedge, ofPred_and]
  refine .inter ?_ (.inter ?_ (.inter ?_ ?_)) <;> refine convex_halfSpace_lt ⟨fun _ _ => ?_, fun _ _ => ?_⟩ _ <;>
    simp <;> ring

/-- The wedge leaves the right half-plane only within a small disc around `0`. -/
private theorem wedge_subset_domain (hk : k ∈ Ioc 0 1) {ε : ℝ} (pos : 0 < ε) (small : ε < k / 8) :
    wedge ε ⊆ domain k := by
  rintro z ⟨h₁, h₂, h₃, h₄⟩
  rcases lt_or_ge 0 z.re with re | re
  · exact .inl ⟨re, abs_lt.2 ⟨by linarith, h₁⟩⟩
  have : ε * ε ≤ ε := mul_le_of_le_one_left pos.le (by linarith [hk.2])
  have x : |z.re| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
  have y : |z.im| < ε :=
    abs_lt.2 ⟨lt_of_mul_lt_mul_left (by linarith) pos.le, lt_of_mul_lt_mul_left (by linarith) pos.le⟩
  right
  rw [Metric.mem_ball, dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- Each point of the domain shares with `0` a convex open part of it, on which Cauchy's theorem applies. -/
private theorem exists_convex (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) :
    ∃ T ⊆ domain k, Convex ℝ T ∧ IsOpen T ∧ 0 ∈ T ∧ q ∈ T := by
  rcases hq with ⟨hx, hy⟩ | hq
  · obtain ⟨ε, pos, small⟩ := exists_between (lt_min hx (div_pos hk.1 (show (0 : ℝ) < 8 by norm_num)))
    rw [lt_min_iff] at small
    rw [abs_lt] at hy
    have square := mul_pos pos pos
    refine ⟨wedge ε, wedge_subset_domain hk pos small.2, convex_wedge ε, isOpen_wedge ε,
      by simpa [wedge] using square, ?_⟩
    exact ⟨hy.2, by linarith [hy.1], by linarith [mul_lt_mul_of_pos_left hy.2 pos, small.1],
      by linarith [mul_lt_mul_of_pos_left hy.1 pos, small.1]⟩
  · exact ⟨_, subset_union_right, convex_ball _ _, Metric.isOpen_ball, by simpa using hk.1, hq⟩

theorem hasDerivAt_φ (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) : HasDerivAt (φ k) (φ' k q) q := by
  obtain ⟨T, subset, convex, isOpen, zero, mem⟩ := exists_convex hk hq
  exact ((differentiableOn_φ' hk).mono subset).hasDerivAt_segmentIntegral convex zero (isOpen.mem_nhds mem)

theorem continuousOn_φ (hk : k ∈ Ioc 0 1) : ContinuousOn (φ k) quarter := by
  refine ContinuousOn.fun_mul (by fun_prop) (ContinuousOn.parametric_intervalIntegral
    (F := fun p : ℂ × ℝ => φ' k (0 + p.2 * (p.1 - 0))) ((continuousOn_φ' hk).comp' (by fun_prop) ?_))
  rintro ⟨q, s⟩ ⟨⟨hx, hy, norm⟩, hs⟩
  rw [uIcc_of_le zero_le_one] at hs
  exact ⟨by simpa using mul_nonneg hs.1 hx, by simpa using mul_nonneg hs.1 hy,
    by simpa [abs_of_nonneg hs.1] using mul_le_one₀ hs.2 (norm_nonneg q) norm⟩

theorem φ_zero (k : ℝ) : φ k 0 = 0 := segmentIntegral.same

theorem φ_ofReal_im (hk : k ∈ Ioc 0 1) (x : ℝ) : (φ k x).im = 0 := by
  simp only [φ, segmentIntegral, sub_zero, zero_add, ← Complex.ofReal_mul, φ'_ofReal,
    intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-! ## On the circle -/

/-- The derivative of `φ` along the circle is `i J`, which is imaginary. -/
private theorem hasDerivAt_re_φ_circle (hk : k ∈ Ioc 0 1) {θ : ℝ} (hθ : θ ∈ acute) :
    HasDerivAt (fun θ : ℝ => (φ k (Complex.exp (θ * Complex.I))).re) 0 θ := by
  have pos := cos_pos_of_acute hθ
  have mem : Complex.exp (θ * Complex.I) ∈ domain k := .inl ⟨by rwa [Complex.exp_ofReal_mul_I_re], by
    rw [Complex.exp_ofReal_mul_I_im, ← sq_lt_one_iff_abs_lt_one]; linarith [sin_sq_add_cos_sq θ, pow_pos pos 2]⟩
  have real := J_on_circle (q := Complex.exp (θ * Complex.I)) hk
    (Edge.path_mem_quarter (e := .inner) (σ := 1) ⟨hθ.1.le, hθ.2.le⟩) (Complex.norm_exp_ofReal_mul_I θ)
  refine (HasDerivAt.fun_comp (θ : ℂ) (f := fun w => Complex.exp (w * Complex.I)) (hasDerivAt_φ hk mem)
    ((hasDerivAt_id' _).mul_const _).cexp).real_of_complex.congr_deriv ?_
  rw [← mul_assoc, mul_comm (φ' k _), real]
  simp

/-- `Re φ` is constant on the circle. -/
theorem re_φ_circle (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (norm : ‖q‖ = 1) : (φ k q).re = (φ k 1).re := by
  have polar := Complex.norm_mul_exp_arg_mul_I q
  rw [norm, Complex.ofReal_one, one_mul] at polar
  have nonneg := Complex.arg_nonneg_iff.2 hq.2.1
  have le : q.arg ≤ π / 2 := Complex.arg_le_pi_div_two_iff.2 (.inl hq.1)
  have continuous : ContinuousOn (fun θ : ℝ => (φ k (Complex.exp (θ * Complex.I))).re) (Icc 0 q.arg) :=
    Complex.continuous_re.comp_continuousOn ((continuousOn_φ hk).comp (f := fun θ : ℝ => Complex.exp (θ * Complex.I))
      (Continuous.continuousOn (by fun_prop))
      fun θ hθ => Edge.path_mem_quarter (e := .inner) (σ := 1) ⟨hθ.1, hθ.2.trans le⟩)
  have deriv (θ : ℝ) (hθ : θ ∈ Ioo 0 q.arg) := hasDerivAt_re_φ_circle hk ⟨hθ.1, hθ.2.trans_le le⟩
  simpa [polar] using le_antisymm (ge_of_hasDerivAt_nonpos' nonneg continuous deriv fun _ _ => le_rfl)
    (le_of_hasDerivAt_nonneg' nonneg continuous deriv fun _ _ => le_rfl)

/-! ## On the imaginary axis -/

private theorem intervalIntegrable_axis (hk : k ∈ Ioc 0 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun u : ℝ => φ' k (u * Complex.I)) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab <| (continuousOn_φ' hk).comp' (by fun_prop)
    fun _ hu => mul_I_mem_quarter ⟨ha.trans hu.1, hu.2.trans hb⟩

private theorem φ_axis (k s : ℝ) : φ k (s * Complex.I) = Complex.I * ∫ u in 0..s, φ' k (u * Complex.I) := by
  rw [← intervalIntegral.mul_integral_comp_affine, φ, segmentIntegral]
  simp only [sub_zero, zero_add, Complex.ofReal_zero, Complex.ofReal_mul, mul_assoc]
  ring

private theorem re_φ_axis (hk : k ∈ Ioc 0 1) (hs : s ∈ Icc 0 1) :
    (φ k (s * Complex.I)).re = -∫ u in 0..s, (φ' k (u * Complex.I)).im := by
  rw [φ_axis, Complex.I_mul_re, neg_inj]
  exact (Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_axis hk le_rfl hs.1 hs.2)).symm

private theorem continuous_ratio : Continuous fun u : ℝ => -u / (1 + u ^ 2) :=
  Continuous.div₀ (by fun_prop) (by fun_prop) fun u => by positivity

/-- The ceiling as an integral along the axis, to be compared with that of `Im φ'`. -/
private theorem log_norm_axis (s : ℝ) : log ‖1 + s * Complex.I‖ = -∫ u in 0..s, -u / (1 + u ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => -log ‖1 + u * Complex.I‖) (fun u _ => ?_)
    (continuous_ratio.intervalIntegrable _ _)]
  · simp
  refine ((((hasDerivAt_id' (u : ℂ)).mul_const Complex.I).const_add 1).log_norm
    (Complex.ne_zero_of_re_pos (by simp))).neg.congr_deriv ?_
  simp [Complex.div_re, Complex.normSq_apply, sq, neg_div]

/-- On the slit, `Re φ` touches its ceiling. -/
theorem re_φ_slit (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Icc 0 σ) :
    (φ (modulus σ) (s * Complex.I)).re = log ‖1 + s * Complex.I‖ := by
  rw [re_φ_axis (modulus_mem hσ) ⟨hs.1, hs.2.trans hσ.2⟩, log_norm_axis, neg_inj]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hs.1] at hu
  obtain ⟨_, -, eq⟩ := exists_φ'_on_slit hσ ⟨hu.1, hu.2.trans hs.2⟩
  exact congrArg Complex.im eq

/-- On the whole imaginary axis, `Re φ` stays under its ceiling. -/
theorem re_φ_axis_le (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Icc 0 1) :
    (φ (modulus σ) (s * Complex.I)).re ≤ log ‖1 + s * Complex.I‖ := by
  have hk := modulus_mem hσ
  have integrable := intervalIntegrable_axis hk le_rfl hs.1 hs.2
  rw [re_φ_axis hk hs, log_norm_axis, neg_le_neg_iff]
  refine intervalIntegral.integral_mono_on hs.1 (continuous_ratio.intervalIntegrable _ _)
    ⟨integrable.1.im, integrable.2.im⟩ fun u hu => ?_
  rcases le_total u σ with h | h
  · obtain ⟨_, -, eq⟩ := exists_φ'_on_slit hσ ⟨hu.1, h⟩
    rw [eq]
  · obtain ⟨y, hy, eq⟩ := φ'_on_cut hσ ⟨h, hu.2.trans hs.2⟩
    simpa [eq, neg_div] using hy.2

/-- `Im φ` is constant on the cut, because `φ'` is imaginary there. -/
theorem im_φ_cut (hσ : σ ∈ Ioc 0 1) (hq : q ∈ cut σ) : (φ (modulus σ) q).im = (φ (modulus σ) Complex.I).im := by
  have hk := modulus_mem hσ
  obtain ⟨re, low, high⟩ := hq
  have nonneg := hσ.1.le.trans low
  have above := intervalIntegrable_axis hk nonneg high le_rfl
  have top := φ_axis (modulus σ) 1
  rw [Complex.ofReal_one, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_axis hk le_rfl nonneg high) above, mul_add, ← φ_axis, ← eq_mul_I re] at top
  rw [top, Complex.add_im, Complex.I_mul_im, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm above,
    intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_, intervalIntegral.integral_zero, add_zero]
  rw [uIcc_of_le high] at hu
  obtain ⟨y, -, eq⟩ := φ'_on_cut hσ ⟨low.trans hu.1, hu.2⟩
  simp [eq]

end DelsarteLimit.Construction
