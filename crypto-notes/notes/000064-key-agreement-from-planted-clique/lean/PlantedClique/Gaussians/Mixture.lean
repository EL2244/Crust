import PlantedClique.Gaussians.Random

/-!
# An experiment with real random numbers and finitely many outcomes

Circuits read bits, and the shared library describes their inputs by a finite `Law`. The mixture is the `Law` of the
bits that are made from real random numbers, for instance by rounding them or by tossing coins with these biases.
-/

noncomputable section

namespace PlantedClique.Random

open Finset MeasureTheory

variable {α β : Type} [MeasurableSpace α]

theorem sum_ex_mass_mul [Fintype β] (μ : Random α) {K : α → Law β} (hK : ∀ φ, Measurable fun a => (K a).ex φ)
    (φ : β → ℝ) : ∑ b, (μ.ex fun a => (K a).mass b) * φ b = μ.ex fun a => (K a).ex φ := by
  have integrable (b : β) : Integrable (fun a => (K a).mass b) μ.toMeasure :=
    .of_bounded (hK _) fun a => (abs_of_nonneg ((K a).mass_nonneg b)).trans_le ((K a).pr_le_one _)
  simp only [ex, Law.ex_eq_sum_mass, integral_finsetSum _ fun b _ => (integrable b).mul_const (φ b), integral_mul_const]

variable [Finite β]

open Classical in
/-- Draw `a` from `μ`, and then one of finitely many outcomes from `K a`. This is meaningful if `K` is measurable. -/
def mixture (μ : Random α) (K : α → Law β) : Law β :=
  letI := Fintype.ofFinite β
  if hK : ∀ φ, Measurable fun a => (K a).ex φ then
    .ofFinset univ (fun b => μ.ex fun a => (K a).mass b) (fun b _ => μ.ex_nonneg fun a => (K a).mass_nonneg b)
      (by simpa using μ.sum_ex_mass_mul hK fun _ => 1)
  else K μ.nonempty.some

/-- A mean over the mixture is taken one draw at a time. -/
theorem ex_mixture (μ : Random α) {K : α → Law β} (φ : β → ℝ)
    (hK : ∀ φ, Measurable fun a => (K a).ex φ := by fun_prop) : (μ.mixture K).ex φ = μ.ex fun a => (K a).ex φ := by
  let _ := Fintype.ofFinite β
  rw [mixture, dite_eq_left hK]
  exact μ.sum_ex_mass_mul hK φ

end PlantedClique.Random
