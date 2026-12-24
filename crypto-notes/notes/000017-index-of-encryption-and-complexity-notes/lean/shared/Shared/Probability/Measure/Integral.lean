import Shared.Probability.Measure.Measurable

/-! # Integrals of real functions, with absolute values and bounds that hold everywhere -/

noncomputable section

open Set Filter Topology
open ENNReal (ofReal)

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {s : Set α}

/-- The union bound. -/
theorem measureReal_exists_le [Fintype ι] (p : ι → α → Prop) : μ.real {a | ∃ i, p i a} ≤ ∑ i, μ.real {a | p i a} :=
  (congrArg μ.real (by ext; simp)).trans_le (measureReal_iUnion_fintype_le fun i => {a | p i a})

namespace Integrable

protected theorem congr_fun (hf : Integrable f μ) (h : ∀ a, f a = g a) : Integrable g μ := hf.congr (.of_forall h)

theorem of_abs_le (hg : Integrable g μ) (hf : Measurable f) (h : ∀ a, |f a| ≤ g a) : Integrable f μ :=
  hg.mono' hf.aestronglyMeasurable (.of_forall h)

theorem of_bounded [IsFiniteMeasure μ] (hf : Measurable f) {C : ℝ} (h : ∀ a, |f a| ≤ C) : Integrable f μ :=
  (integrable_const C).of_abs_le hf h

theorem mul_bounded (hf : Integrable f μ) (hg : Measurable g) {C : ℝ} (h : ∀ a, |g a| ≤ C) :
    Integrable (fun a => f a * g a) μ := hf.mul_bdd hg.aestronglyMeasurable (.of_forall h)

theorem ofReal_integral (hf : Integrable f μ) (h : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) = ∫⁻ a, ENNReal.ofReal (f a) ∂μ := ofReal_integral_eq_lintegral_ofReal hf (.of_forall h)

end Integrable

theorem integral_congr (h : ∀ a, f a = g a) : ∫ a, f a ∂μ = ∫ a, g a ∂μ := integral_congr_ae (.of_forall h)

theorem integral_ite_one {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    ∫ a, (if p a then (1 : ℝ) else 0) ∂μ = μ.real {a | p a} :=
  (integral_congr fun a => by by_cases h : p a <;> simp [h]).trans (integral_indicator_one hp)

theorem abs_integral_le_of_abs_le (hg : Integrable g μ) (h : ∀ a, |f a| ≤ g a) : |∫ a, f a ∂μ| ≤ ∫ a, g a ∂μ :=
  norm_integral_le_of_norm_le (f := f) hg (.of_forall h)

theorem abs_integral_le_const [IsProbabilityMeasure μ] {C : ℝ} (h : ∀ a, |f a| ≤ C) : |∫ a, f a ∂μ| ≤ C := by
  simpa using abs_integral_le_of_abs_le (integrable_const (μ := μ) C) h

/-- Markov's inequality. -/
theorem measureReal_le_integral (hs : MeasurableSet s) (hf : Integrable f μ) (h0 : ∀ a, 0 ≤ f a) (h : ∀ a ∈ s, 1 ≤ f a) :
    μ.real s ≤ ∫ a, f a ∂μ :=
  (integral_indicator_one hs).ge.trans (integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => zero_le_one)) hf
    (.of_forall (indicator_le' h fun a _ => h0 a)))

/-- The Cauchy–Schwarz inequality. -/
theorem sq_integral_mul_le (hf : Integrable (fun a => f a ^ 2) μ) (hg : Integrable (fun a => g a ^ 2) μ) :
    (∫ a, f a * g a ∂μ) ^ 2 ≤ (∫ a, f a ^ 2 ∂μ) * ∫ a, g a ^ 2 ∂μ := by
  by_cases hfg : Integrable (fun a => f a * g a) μ
  · have quadratic (t : ℝ) : 0 ≤ (∫ a, f a ^ 2 ∂μ) * (t * t) + 2 * (∫ a, f a * g a ∂μ) * t + ∫ a, g a ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const,
        ← integral_add (hf.mul_const _) ((hfg.const_mul 2).mul_const t),
        ← integral_add ((hf.mul_const _).fun_add ((hfg.const_mul 2).mul_const t)) hg]
      exact integral_nonneg fun a => (sq_nonneg (f a * t + g a)).trans_eq (by ring)
    have h := discrim_le_zero quadratic
    rw [discrim] at h
    linarith
  · rw [integral_undef hfg, zero_pow two_ne_zero]
    positivity

/-! ## Densities -/

theorem integrable_withDensity (hg : Measurable g) (h0 : ∀ a, 0 ≤ g a) (_ : Measurable f) :
    Integrable f (μ.withDensity fun a => ofReal (g a)) ↔ Integrable (fun a => g a * f a) μ := by
  simp only [integrable_withDensity_iff hg.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (h0 _), mul_comm]

theorem integral_withDensity (hg : Measurable g) (h0 : ∀ a, 0 ≤ g a) (_ : Measurable f) :
    ∫ a, f a ∂(μ.withDensity fun a => ofReal (g a)) = ∫ a, g a * f a ∂μ := by
  simp only [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

theorem measureReal_withDensity (hg : Measurable g) (h0 : ∀ a, 0 ≤ g a) (hs : MeasurableSet s) :
    (μ.withDensity fun a => ofReal (g a)).real s = ∫ a, s.indicator g a ∂μ := by
  rw [Measure.real, withDensity_apply _ hs, integral_indicator hs,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hg.aestronglyMeasurable]

/-! ## Limits and sums -/

/-- Dominated convergence. -/
theorem tendsto_integral_of_dominated {F : ℕ → α → ℝ} (hF : ∀ n, Measurable (F n)) (hg : Integrable g μ)
    (bound : ∀ n a, |F n a| ≤ g a) (limit : ∀ᵐ a ∂μ, Tendsto (F · a) atTop (𝓝 (f a))) :
    Tendsto (fun n => ∫ a, F n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) :=
  tendsto_integral_of_dominated_convergence g (fun n => (hF n).aestronglyMeasurable) hg (fun n => .of_forall (bound n)) limit

theorem hasSum_integral [Countable ι] {F : ι → α → ℝ} (_ : ∀ i, Measurable (F i)) (hF : ∀ i, Integrable (F i) μ)
    (_ : Measurable f) (total : Summable fun i => ∫ a, |F i a| ∂μ) (sum : ∀ a, HasSum (F · a) (f a)) :
    HasSum (fun i => ∫ a, F i a ∂μ) (∫ a, f a ∂μ) := by
  simpa only [fun a => (sum a).tsum_eq] using hasSum_integral_of_summable_integral_norm hF total

end MeasureTheory
