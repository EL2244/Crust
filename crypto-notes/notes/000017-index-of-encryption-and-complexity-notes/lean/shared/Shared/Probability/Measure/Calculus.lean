import Shared.Probability.Measure.Integral

/-! # Integrals on the line, and differentiation under the integral sign -/

noncomputable section

open Set Filter Topology MeasureTheory

variable {f : ℝ → ℝ} {a b x : ℝ}

theorem IntervalIntegrable.of_bounded (hf : Measurable f) {C : ℝ} (h : ∀ x ∈ uIcc a b, |f x| ≤ C) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => h x (uIoc_subset_uIcc hx))

theorem intervalIntegral.abs_integral_le_mul {C : ℝ} (h : ∀ x ∈ uIcc a b, |f x| ≤ C) : |∫ x in a..b, f x| ≤ C * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f := f) fun x hx => h x (uIoc_subset_uIcc hx)

theorem Continuous.hasDerivAt_integral (hf : Continuous f) (a b : ℝ) : HasDerivAt (fun u => ∫ x in a..u, f x) (f b) b :=
  (hf.integral_hasStrictDerivAt a b).hasDerivAt

namespace MeasureTheory

theorem integral_comp_affine (_ : Measurable f) (_ : a ≠ 0) (b : ℝ) : ∫ x, f (a * x + b) = |a|⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_mul_left (fun y => f (y + b)), integral_add_right_eq_self, abs_inv, smul_eq_mul]

theorem Integrable.comp_affine (hf : Integrable f) (_ : Measurable f) (ha : a ≠ 0) (b : ℝ) : Integrable fun x => f (a * x + b) :=
  (hf.comp_add_right b).comp_mul_left' ha

theorem integrable_of_intervalIntegral_le (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) {C : ℝ}
    (h : ∀ n : ℕ, ∫ x in (-n : ℝ)..n, f x ≤ C) : Integrable f :=
  integrable_of_intervalIntegral_norm_bounded (a := fun n : ℕ => -(n : ℝ)) C (fun _ => hf.integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (.of_forall fun n => by simpa only [Real.norm_of_nonneg (h0 _)] using h n)

theorem tendsto_intervalIntegral (_ : Measurable f) (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x in (-n : ℝ)..n, f x) atTop (𝓝 (∫ x, f x)) :=
  intervalIntegral_tendsto_integral hf (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

/-- Differentiation under the integral sign. The derivative is measurable because it is a limit of slopes. -/
theorem hasDerivAt_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {F F' : ℝ → α → ℝ} {g : α → ℝ} {l u : ℝ}
    (hx : x ∈ Ioo l u) (mF : ∀ t, Measurable (F t)) (hF : Integrable (F x) μ) (hg : Integrable g μ)
    (bound : ∀ t ∈ Ioo l u, ∀ a, |F' t a| ≤ g a) (deriv : ∀ t ∈ Ioo l u, ∀ a, HasDerivAt (F · a) (F' t a) t) :
    HasDerivAt (fun t => ∫ a, F t a ∂μ) (∫ a, F' x a ∂μ) x := by
  have mF' : Measurable (F' x) := measurable_of_tendsto_metrizable' (f := fun t a => slope (F · a) x t) (𝓝[≠] x)
    (fun t => by simp only [slope_def_field]; fun_prop) (tendsto_pi_nhds.2 fun a => (deriv x hx a).tendsto_slope)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (Ioo_mem_nhds hx.1 hx.2)
    (.of_forall fun t => (mF t).aestronglyMeasurable) hF mF'.aestronglyMeasurable (.of_forall fun a t ht => bound t ht a) hg
    (.of_forall fun a t ht => deriv t ht a)).2

end MeasureTheory
