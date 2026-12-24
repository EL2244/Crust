import Bisection.Background.Independence
import Bisection.Definitions
import Shared.Probability.Gaussian.Density

/-! # Independent Gaussians

The rules for product measures, as they read for `gaussians ι`. -/

open Function MeasureTheory
open ProbabilityTheory hiding stdGaussian
open scoped ENNReal

namespace Bisection

variable {ι κ η : Type}

instance isProbabilityMeasure_gaussians : IsProbabilityMeasure (gaussians ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem gaussians_eq_stdGaussian [Fintype ι] : gaussians ι = stdGaussian ι := Measure.infinitePi_eq_pi _

/-- Each variable is a standard Gaussian. -/
theorem gaussians_map_eval (i : ι) : (gaussians ι).map (fun Z => Z i) = stdNormal := Measure.infinitePi_map_eval _ i

/-- All signs can be reversed. -/
theorem gaussians_map_neg : (gaussians ι).map (fun Z => -Z) = gaussians ι :=
  (Measure.infinitePi_map_pi _ fun _ => measurable_neg).trans (by simp [gaussians, gaussianReal_map_neg])

/-- Variables can be renamed or dropped. -/
theorem gaussians_map_comp {e : κ → ι} (he : Injective e) : (gaussians ι).map (fun Z => Z ∘ e) = gaussians κ :=
  Measure.map_infinitePi_infinitePi_of_inj he

theorem gaussians_real_comp {e : κ → ι} (he : Injective e) {A : Set (κ → ℝ)} (hA : MeasurableSet A) :
    (gaussians ι).real {Z | Z ∘ e ∈ A} = (gaussians κ).real A := by
  rw [← gaussians_map_comp he, map_measureReal_apply (measurable_comp_right e) hA]
  rfl

/-- Two disjoint families among the variables are independent. -/
theorem gaussians_map_comp_prod {e : κ → ι} {e' : η → ι} (he : Injective e) (he' : Injective e')
    (apart : ∀ k k', e k ≠ e' k') :
    (gaussians ι).map (fun Z => (Z ∘ e, Z ∘ e')) = (gaussians κ).prod (gaussians η) := by
  have independent : IndepFun (fun Z => Z ∘ e) (fun Z => Z ∘ e') (gaussians ι) :=
    indepFun_of_dependsOn _ (s := Set.range e) (t := Set.range e') (measurable_comp_right e) (measurable_comp_right e')
      (fun _ _ same => funext fun k => same _ ⟨k, rfl⟩) (fun _ _ same => funext fun k => same _ ⟨k, rfl⟩)
      (Set.disjoint_range_iff.2 apart)
  rw [independent.map_prod_eq_prod_map_map (measurable_comp_right e).aemeasurable
    (measurable_comp_right e').aemeasurable, gaussians_map_comp he, gaussians_map_comp he']

/-- The variables in `s` can be drawn again. -/
theorem gaussians_map_piecewise (s : Set ι) [DecidablePred (· ∈ s)] :
    ((gaussians ι).prod (gaussians ι)).map (fun p => s.piecewise p.2 p.1) = gaussians ι :=
  infinitePi_map_piecewise _ s

/-- The variables in `s` can be integrated first. -/
theorem lintegral_gaussians_piecewise (s : Set ι) [DecidablePred (· ∈ s)] {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z, f Z ∂gaussians ι = ∫⁻ Z, ∫⁻ Z', f (s.piecewise Z' Z) ∂gaussians ι ∂gaussians ι := by
  conv_lhs => rw [← gaussians_map_piecewise s]
  rw [lintegral_map hf (measurable_piecewise s), lintegral_prod _ (hf.fun_comp (measurable_piecewise s)).aemeasurable]

/-- One variable can be integrated first. -/
theorem lintegral_gaussians_update [DecidableEq ι] (i : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Z, F Z ∂gaussians ι = ∫⁻ Z, ∫⁻ z, F (update Z i z) ∂stdNormal ∂gaussians ι := by
  rw [lintegral_gaussians_piecewise {i} hF]
  refine lintegral_congr fun Z => ?_
  rw [← gaussians_map_eval i, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [Set.piecewise_singleton]

theorem gaussians_apply_update [DecidableEq ι] (i : ι) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    gaussians ι A = ∫⁻ Z, stdNormal {z | update Z i z ∈ A} ∂gaussians ι := by
  rw [← lintegral_indicator_one hA, lintegral_gaussians_update i (measurable_one.indicator hA)]
  exact lintegral_congr fun Z => lintegral_indicator_one (measurable_update Z hA)

theorem hasLaw_gaussians_comp {e : η → ι} (he : Injective e) : HasLaw (· ∘ e) (gaussians η) (gaussians ι) :=
  ⟨(measurable_comp_right e).aemeasurable, gaussians_map_comp he⟩

/-- What holds almost surely for independent Gaussians holds almost surely for any family of distinct variables. -/
theorem ae_gaussians_comp {e : η → ι} (he : Injective e) {P : (η → ℝ) → Prop} (h : ∀ᵐ Z ∂gaussians η, P Z) :
    ∀ᵐ Z ∂gaussians ι, P (Z ∘ e) :=
  ae_of_ae_map (measurable_comp_right e).aemeasurable (by rwa [gaussians_map_comp he])

end Bisection
