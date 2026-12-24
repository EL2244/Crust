import PlantedClique.Gaussians.Hermite

/-!
# Likelihood ratios

If two experiments differ in one draw only, and that draw's likelihood ratio can be read from the outcome, then it is
the ratio of the two experiments. The ratios of independent experiments multiply. Section 14.7 compares a real run with
a null run in this way.
-/

noncomputable section

namespace PlantedClique.Random

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι] {μ ν : Random α} {W : α → ℝ}

/-- The likelihood ratio of `μ` to `ν` is `W`. -/
structure HasDensity (μ ν : Random α) (W : α → ℝ) : Prop where
  measurable : Measurable W
  nonneg : ∀ a, 0 ≤ W a
  eq : μ.toMeasure = ν.toMeasure.withDensity fun a => .ofReal (W a)

namespace HasDensity

/-- A mean over `μ` is a weighted mean over `ν`. -/
theorem ex_eq (h : HasDensity μ ν W) {f : α → ℝ} (hf : Measurable f := by fun_prop) :
    μ.ex f = ν.ex fun a => W a * f a := by
  rw [ex, h.eq, integral_withDensity h.measurable h.nonneg hf, ex]

theorem integrable (h : HasDensity μ ν W) : Integrable W ν.toMeasure :=
  ((integrable_withDensity (μ := ν.toMeasure) h.measurable h.nonneg (measurable_const (a := 1))).1
    (h.eq ▸ integrable_const (μ := μ.toMeasure) 1)).congr_fun fun _ => mul_one _

theorem lintegral_eq (h : HasDensity μ ν W) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂μ = ∫⁻ a, .ofReal (W a) * f a ∂ν :=
  h.eq ▸ lintegral_withDensity_eq_lintegral_mul _ h.measurable.ennreal_ofReal hf

theorem of_lintegral (measurable : Measurable W) (nonneg : ∀ a, 0 ≤ W a)
    (h : ∀ f, Measurable f → ∫⁻ a, f a ∂μ = ∫⁻ a, .ofReal (W a) * f a ∂ν) : HasDensity μ ν W :=
  ⟨measurable, nonneg, Measure.ext_of_lintegral _ fun f hf =>
    (h f hf).trans (lintegral_withDensity_eq_lintegral_mul _ measurable.ennreal_ofReal hf).symm⟩

/-- A common draw at the start does not change the ratio. -/
theorem after {ρ : Random β} {μ ν : β → Random α} (nonneg : ∀ a, 0 ≤ W a)
    (h : ∀ᵐ b ∂ρ.toMeasure, HasDensity (μ b) (ν b) W) (hμ : Measurable μ := by fun_prop)
    (hν : Measurable ν := by fun_prop) (measurable : Measurable W := by fun_prop) :
    HasDensity (ρ.bind μ) (ρ.bind ν) W := by
  refine of_lintegral measurable nonneg fun f hf => ?_
  rw [ρ.lintegral_bind hμ hf, ρ.lintegral_bind hν (by fun_prop)]
  exact lintegral_congr_ae (h.mono fun b h => h.lintegral_eq hf)

/-- Nor does a common draw at the end, if the ratio can still be read from its result. -/
theorem before (h : HasDensity μ ν W) {K : α → Random β} {V : β → ℝ} (nonneg : ∀ b, 0 ≤ V b)
    (same : ∀ a, ∀ᵐ b ∂(K a).toMeasure, V b = W a) (hK : Measurable K := by fun_prop)
    (hV : Measurable V := by fun_prop) : HasDensity (μ.bind K) (ν.bind K) V := by
  refine of_lintegral hV nonneg fun f hf => ?_
  rw [μ.lintegral_bind hK hf, ν.lintegral_bind hK (by fun_prop),
    h.lintegral_eq (f := fun a => ∫⁻ b, f b ∂K a) (hf.lintegral_kernel (κ := kernel hK))]
  exact lintegral_congr fun a => (lintegral_const_mul _ hf).symm.trans <|
    lintegral_congr_ae ((same a).mono fun b e => by simp only [e])

/-- The ratios of independent experiments multiply. It is enough to check this on boxes. -/
protected theorem pi {μ ν : ι → Random α} {W : ι → α → ℝ} (h : ∀ i, HasDensity (μ i) (ν i) (W i)) :
    HasDensity (pi μ) (pi ν) fun x => ∏ i, W i (x i) := by
  have nonneg (x : ι → α) : 0 ≤ ∏ i, W i (x i) := prod_nonneg fun i _ => (h i).nonneg _
  refine ⟨Finset.measurable_fun_prod _ fun i _ => (h i).measurable.fun_comp (measurable_pi_apply i), nonneg,
    Measure.pi_eq fun s hs => ?_⟩
  rw [withDensity_apply _ (.univ_pi hs), toMeasure_pi, Measure.restrict_pi_pi,
    ← (Integrable.fintype_prod fun i => (h i).integrable.restrict).ofReal_integral nonneg,
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h i).nonneg]
  refine prod_congr rfl fun i _ => ?_
  rw [(h i).eq, withDensity_apply _ (hs i), (h i).integrable.restrict.ofReal_integral (h i).nonneg]

end HasDensity

/-- The likelihood ratio of a shifted Gaussian vector. -/
theorem hasDensity_shift (r : ℝ) (S : ι → ℝ) :
    HasDensity ((gaussian ι).map (r • S + ·)) (gaussian ι) fun G => shiftDensity r (S ⬝ᵥ G) (S ⬝ᵥ S) := by
  refine ⟨by fun_prop, fun _ => (Real.exp_pos _).le, ?_⟩
  rw [toMeasure_map _]
  refine (stdGaussian_map_add (r • S)).trans (congrArg _ (funext fun G => ?_))
  simp only [shiftDensity, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]

end PlantedClique.Random
