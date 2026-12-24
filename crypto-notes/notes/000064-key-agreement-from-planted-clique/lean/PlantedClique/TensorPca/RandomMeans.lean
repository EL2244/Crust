import CliqueToHypergraph.Signs.Basic
import PlantedClique.Gaussians.Averages
import PlantedClique.Gaussians.Mixture

/-!
# Signs whose means are random

Lemmas 14.9 and 14.10 are proved on signs. The means of these signs depend on real numbers that were drawn earlier, such
as a secret or some Gaussian noise. This file has the few facts that are needed to average over those numbers.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset MeasureTheory

variable {I α : Type} [Fintype I] [MeasurableSpace α]

@[fun_prop] theorem measurable_clip {u : α → ℝ} (hu : Measurable u) : Measurable fun a => clip (u a) :=
  clip_mono.measurable.comp hu

theorem integrable_clip {μ : Measure α} [IsProbabilityMeasure μ] {u : α → ℝ} (hu : Measurable u := by fun_prop) :
    Integrable (fun a => clip (u a)) μ :=
  .of_bounded (measurable_clip hu) fun _ => abs_clip_le _

@[fun_prop] theorem measurable_ex_signs {a : α → I → ℝ} (ha : Measurable a) (f : (I → Bool) → ℝ) :
    Measurable fun x => (signs (a x)).ex f := by
  classical
  simp only [Law.ex_eq_sum_mass, signs, Law.mass_pi]
  simp only [Law.mass_def, Law.pr_eq, ex_randomSign]
  fun_prop

/-- Averaging over the signs before taking the absolute value can only make a mean smaller. -/
theorem meanLE_ex_signs (μ : Random (I → ℝ)) (φ : (I → Bool) → ℝ) :
    μ.MeanLE (fun S => (signs S).ex φ) ((μ.mixture signs).ex fun y => |φ y|) := by
  obtain ⟨_, largest⟩ := Finite.exists_max fun y => abs |φ y|
  have absolute : μ.MeanLE (fun S => (signs S).ex fun y => |φ y|) ((μ.mixture signs).ex fun y => |φ y|) :=
    .of_nonneg (.of_bounded (by fun_prop) fun _ => Law.abs_ex_le_const _ largest)
      (fun _ => Law.ex_nonneg _ _ fun _ => abs_nonneg _) (μ.ex_mixture _).ge
  exact absolute.of_le (ae_of_all _ fun _ => Law.abs_ex_le _ _)

/-- If the mean of each sign is a function of a Gaussian of its own, then the signs are still independent. -/
theorem ex_gaussian_signs (m : I → ℝ → ℝ) (measurable : ∀ i, Measurable (m i)) (f : (I → Bool) → ℝ) :
    ((gaussian I).ex fun G => (signs fun i => m i (G i)).ex f)
      = (signs fun i => ∫ z, clip (m i z) ∂stdNormal).ex f := by
  classical
  have mass (t : ℝ) (b : Bool) : (randomSign t).mass b = (1 + clip t * sgn b) / 2 := by
    rw [Law.mass_def, Law.pr_eq, ex_randomSign]
    cases b <;> simp [sub_eq_add_neg]
  have mean (i : I) : |∫ z, clip (m i z) ∂stdNormal| ≤ 1 := abs_integral_le_const fun _ => abs_clip_le _
  -- On both sides, the probability of a string `y` is a product with one factor for each Gaussian.
  rw [← (gaussian I).sum_ex_mass_mul (by fun_prop), Law.ex_eq_sum_mass]
  refine sum_congr rfl fun y _ => congrArg (· * f y) ?_
  simp only [signs, Law.mass_pi, mass, clip_of_abs_le (mean _)]
  refine (integral_prod_stdGaussian fun i z => (1 + clip (m i z) * sgn (y i)) / 2).trans (prod_congr rfl fun i _ => ?_)
  rw [integral_div, integral_add (integrable_const 1) ((integrable_clip (measurable i)).mul_const _),
    integral_mul_const]
  simp

end PlantedClique.Pca
