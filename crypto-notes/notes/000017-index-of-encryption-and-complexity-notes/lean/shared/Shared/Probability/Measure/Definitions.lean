import Mathlib
import Shared.Probability.Definitions

/-! # Statistical distance between measures, and finite laws as measures -/

noncomputable section

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The statistical (total variation) distance between two probability measures. -/
protected def MeasureTheory.Measure.statDist (μ ν : Measure α) : ℝ :=
  ⨆ s : {s : Set α // MeasurableSet s}, |μ.real s - ν.real s|

/-- A law with finite support, as a measure. -/
def Law.toMeasure (μ : Law α) : Measure α := ∑ a ∈ μ.support, ENNReal.ofReal (μ.mass a) • Measure.dirac a
