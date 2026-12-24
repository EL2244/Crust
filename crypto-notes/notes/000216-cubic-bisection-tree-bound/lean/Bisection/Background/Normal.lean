import Shared.Probability.Gaussian.Basic

/-! # Series of Gaussians

A limit of Gaussians is Gaussian, and a series of Gaussians converges almost surely if the variances decay
geometrically. -/

open Filter Topology MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Bisection

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {v : ℝ≥0} {F : ℕ → Ω → ℝ} {V : ℕ → ℝ≥0}

/-- An almost sure limit of Gaussians is Gaussian, since the Fourier transforms converge. -/
theorem hasLaw_gaussian_of_tendsto [IsProbabilityMeasure P] (hF : ∀ n, HasLaw (F n) (gaussianReal 0 (V n)) P)
    (hf : AEMeasurable f P) (limit : ∀ᵐ ω ∂P, Tendsto (F · ω) atTop (𝓝 (f ω))) (hV : Tendsto V atTop (𝓝 v)) :
    HasLaw f (gaussianReal 0 v) P := by
  have weakly := (tendstoInDistribution_of_ae_tendsto (fun n => (hF n).aemeasurable) hf limit).tendsto
  refine ⟨hf, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have transform : Continuous fun w => charFun (gaussianReal 0 w) t := by
    simp only [charFun_gaussianReal]
    fun_prop
  exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 weakly t)
    (((transform.tendsto v).comp hV).congr fun n => congrArg (charFun · t) (hF n).map_eq.symm)

theorem lintegral_comp_gaussian (hf : HasLaw f (gaussianReal 0 v) P) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (f ω) ∂P = ∫⁻ z, G (√v * z) ∂stdNormal := by
  have scaled := gaussianReal_toNNReal 0 v
  simp only [Real.toNNReal_coe, zero_add] at scaled
  rw [hf.lintegral_comp hG.aemeasurable, scaled, lintegral_map hG (by fun_prop)]

/-- The mean of the absolute value is at most the standard deviation. -/
theorem lintegral_abs_gaussian_le (hf : HasLaw f (gaussianReal 0 v) P) {s : ℝ} (hs : 0 ≤ s) (small : (v : ℝ) ≤ s ^ 2) :
    ∫⁻ ω, .ofReal |f ω| ∂P ≤ .ofReal s := by
  rw [lintegral_comp_gaussian hf (G := fun x => .ofReal |x|) (by fun_prop),
    ← Integrable.ofReal_integral (by integrable_by_growth) fun _ => abs_nonneg _]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (sqrt_le_iff.2 ⟨hs, small⟩))
  simp only [abs_mul, integral_const_mul, integral_abs_stdNormal, abs_of_nonneg (sqrt_nonneg v)]
  exact mul_le_of_le_one_right (sqrt_nonneg v) ((div_le_one sqrt_two_pi_pos).2 two_le_sqrt_two_pi)

/-- If the standard deviations decay geometrically, then the sum of the absolute values has a finite mean, and so the
series converges almost surely. -/
theorem ae_summable_gaussian (hF : ∀ k, HasLaw (F k) (gaussianReal 0 (V k)) P) {q : ℝ} (hq : 0 ≤ q) (lt_one : q < 1)
    (small : ∀ k, (V k : ℝ) ≤ (q ^ k) ^ 2) : ∀ᵐ ω ∂P, Summable (F · ω) := by
  refine (summable_norm_of_tsum_eLpNorm_ne_top (f := F) le_rfl
    (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k, q ^ k)) ?_)).mono fun _ => .of_norm
  simp only [fun k => eLpNorm_one_eq_lintegral_enorm (hF k).aemeasurable.aestronglyMeasurable, enorm_eq_ofReal_abs]
  rw [ENNReal.ofReal_tsum_of_nonneg (pow_nonneg hq) (summable_geometric_of_lt_one hq lt_one)]
  exact ENNReal.tsum_le_tsum fun k => lintegral_abs_gaussian_le (hF k) (pow_nonneg hq k) (small k)

end Bisection
