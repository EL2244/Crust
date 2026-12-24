import Shared.Probability.PMF
import Shared.Probability.Measure.Distance

/-! # The measure of a law is the measure of its mass function -/

open MeasureTheory

theorem Law.toMeasure_eq_toPMF_toMeasure {α : Type*} [MeasurableSpace α] (μ : Law α) : μ.toMeasure = μ.toPMF.toMeasure := by
  refine Measure.ext fun s hs => ?_
  rw [μ.toMeasure_apply, μ.toPMF.toMeasure_apply hs,
    tsum_eq_sum (s := μ.support) fun a ha => by simp [Law.toPMF_apply, Law.mass_eq_zero ha]]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ s <;> simp [Measure.dirac_apply' _ hs, h, Law.toPMF_apply]
