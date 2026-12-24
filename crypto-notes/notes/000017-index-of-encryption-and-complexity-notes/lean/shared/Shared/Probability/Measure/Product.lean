import Shared.Probability.Measure.Integral

/-! # Experiments in two steps -/

noncomputable section

namespace MeasureTheory

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β}

theorem measurable_map_of_uncurry [SFinite ν] {φ : α → β → γ} (hφ : Measurable fun p : α × β => φ p.1 p.2) :
    Measurable fun a => ν.map (φ a) := by
  simpa only [Function.comp_def, Measure.map_map hφ measurable_prodMk_left] using
    (Measure.measurable_map _ hφ).comp (Measurable.map_prodMk_left (ν := ν))

theorem _root_.Measurable.integral_kernel {κ : α → Measure β} {f : β → ℝ} (hf : Measurable f) (hκ : Measurable κ) :
    Measurable fun a => ∫ b, f b ∂κ a :=
  (hf.stronglyMeasurable.integral_kernel (κ := ⟨κ, hκ⟩)).measurable

@[fun_prop] theorem _root_.Measurable.integral_prod_right [SFinite ν] {f : α → β → ℝ}
    (hf : Measurable fun p : α × β => f p.1 p.2) : Measurable fun a => ∫ b, f a b ∂ν :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- The mean under a mixture is the mean of the means. -/
theorem integral_bind {κ : α → Measure β} {f : β → ℝ} (hκ : Measurable κ) (_ : Measurable f) (hf : Integrable f (μ.bind κ)) :
    ∫ b, f b ∂μ.bind κ = ∫ a, ∫ b, f b ∂κ a ∂μ :=
  ProbabilityTheory.Kernel.integral_comp (κ := .const Unit μ) (η := ⟨κ, hκ⟩) (a := ()) hf

theorem measureReal_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ a, ν.real {b | (a, b) ∈ s} ∂μ := by
  rw [Measure.real, Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable (.of_forall fun _ => measure_lt_top _ _)).symm

end MeasureTheory
