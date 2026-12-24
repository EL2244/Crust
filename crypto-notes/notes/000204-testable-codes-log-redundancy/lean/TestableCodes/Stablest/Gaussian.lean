import Shared.Probability.Gaussian.Linear

/-!
# Quantiles and reflections of Gaussians

Textbook facts about the standard normal law. Its density is `φ` and its distribution function is `Φ`.
-/

noncomputable section

namespace TestableCodes.Stablest
open Filter MeasureTheory Set

variable {p t : ℝ}

/-- The `p`-quantile `Φ⁻¹ (p)` of a standard Gaussian, for `0 < p < 1`. -/
def quantile : ℝ → ℝ := Function.invFun normalCDF

theorem normalCDF_quantile (hp : p ∈ Ioo 0 1) : normalCDF (quantile p) = p :=
  Function.invFun_eq <| mem_range_of_exists_le_of_exists_ge continuous_normalCDF
    (tendsto_normalCDF_atBot.eventually (ge_mem_nhds hp.1)).exists
    (tendsto_normalCDF_atTop.eventually (le_mem_nhds hp.2)).exists

theorem normalCDF_le_iff (hp : p ∈ Ioo 0 1) : normalCDF t ≤ p ↔ t ≤ quantile p := by
  rw [← normalCDF_strictMono.le_iff_le (a := t), normalCDF_quantile hp]

theorem hasDerivAt_quantile (hp : p ∈ Ioo 0 1) : HasDerivAt quantile (normalPDF (quantile p))⁻¹ p := by
  have strict : HasStrictDerivAt normalCDF (normalPDF (quantile p)) (quantile p) :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (.of_forall hasDerivAt_normalCDF) continuous_normalPDF.continuousAt
  have inverse := strict.to_local_left_inverse (g := quantile) (normalPDF_pos _).ne'
    (.of_forall (Function.leftInverse_invFun normalCDF_strictMono.injective))
  simpa only [normalCDF_quantile hp] using inverse.hasDerivAt

/-- `Φ` of a standard Gaussian is uniform on `[0, 1]`. -/
theorem stdNormal_normalCDF_le (p : ℝ) : stdNormal.real {t | normalCDF t ≤ p} = max 0 (min 1 p) := by
  obtain low | pos := le_or_gt p 0
  · simp [fun t => (low.trans_lt (normalCDF_pos t)).not_ge, low]
  obtain high | lt := le_or_gt 1 p
  · simp [fun t => (normalCDF_le_one t).trans high, high]
  simp only [min_eq_right lt.le, max_eq_right pos.le, normalCDF_le_iff ⟨pos, lt⟩]
  exact normalCDF_quantile ⟨pos, lt⟩

/-- A reflection of the plane preserves the law of two independent standard Gaussians. -/
theorem stdNormal_prod_map_reflect {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) :
    (stdNormal.prod stdNormal).map (fun g => (a * g.1 + b * g.2, b * g.1 - a * g.2)) = stdNormal.prod stdNormal := by
  rw [← stdGaussian_map_eval (), Measure.map_prod_map _ _ (measurable_pi_apply ()) (measurable_pi_apply ())]
  conv_rhs => rw [← stdGaussian_prod_map_rotate unit]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem setIntegral_stdNormal {s : Set ℝ} (hs : MeasurableSet s) (h : ℝ → ℝ) :
    ∫ t in s, h t ∂stdNormal = ∫ t in s, normalPDF t * h t := by
  simp only [← integral_indicator hs, indicator_mul_right]
  exact ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero

/-- The fundamental theorem of calculus for a Gaussian integral. -/
theorem hasDerivAt_integral_below {h : ℝ → ℝ} (cont : Continuous h) (bounded : ∀ t, |h t| ≤ 1) (a : ℝ) :
    HasDerivAt (fun b => ∫ t in Iic b, h t ∂stdNormal) (normalPDF a * h a) a := by
  have integrable (b : ℝ) : IntegrableOn (fun t => normalPDF t * h t) (Iic b) :=
    (integrable_normalPDF.mul_bdd cont.aestronglyMeasurable (.of_forall bounded)).integrableOn
  have density : Continuous fun t => normalPDF t * h t := by fun_prop
  simpa only [setIntegral_stdNormal measurableSet_Iic, hasDerivAt_sub_const_iff,
    ← intervalIntegral.integral_Iic_sub_Iic (integrable _) (integrable _)] using density.hasDerivAt_integral 0 a

end TestableCodes.Stablest
