import Shared.Probability.Divergence.KullbackLeibler
import Shared.Probability.PMF

/-!
# The divergence of two laws is the divergence of their measures

The inclusion of supports is absolute continuity. When it holds, `klDiv` is Mathlib's `InformationTheory.klDiv`, and
when it fails, the latter is infinite.
-/

noncomputable section

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {μ ν : Law α}

theorem Law.absolutelyContinuous_toPMF_iff : μ.toPMF.toMeasure ≪ ν.toPMF.toMeasure ↔ μ.support ⊆ ν.support := by
  have null (ρ : Law α) (s : Set α) : ρ.toPMF.toMeasure s = 0 ↔ ∀ a ∈ ρ.support, a ∉ s := by
    rw [← measureReal_eq_zero_iff, toPMF_toMeasure_real, pr_eq_zero_iff]
  refine ⟨fun h a ha => ?_, fun h s hs => (null μ s).2 fun a ha => (null ν s).1 hs a (h ha)⟩
  exact not_not.1 ((null μ {a | a ∉ ν.support}).1 (h ((null ν _).2 fun _ => not_not.2)) a ha)

theorem klDiv_toPMF (h : μ.support ⊆ ν.support) :
    InformationTheory.klDiv μ.toPMF.toMeasure ν.toPMF.toMeasure = ENNReal.ofReal (klDiv μ ν) := by
  have continuous := Law.absolutelyContinuous_toPMF_iff.2 h
  have integrable (φ : α → ℝ) : Integrable φ μ.toPMF.toMeasure := by
    rw [← PMF.restrict_toMeasure_support, Law.support_toPMF]
    exact IntegrableOn.finset
  have point (ρ : Law α) (a : α) : (ρ.toPMF.toMeasure {a}).toReal = ρ.mass a := ρ.toPMF_toMeasure_real {a}
  rw [InformationTheory.klDiv_of_ac_of_integrable continuous (integrable _), probReal_univ, probReal_univ,
    add_sub_cancel_right, Law.integral_toPMF]
  refine congrArg _ (μ.ex_congr_support fun a ha => congrArg Real.log ?_)
  rw [eq_div_iff (Law.mass_pos (h ha)).ne', ← point, ← point, ← Measure.setLIntegral_rnDeriv continuous {a},
    lintegral_singleton, ENNReal.toReal_mul]

theorem klDiv_toPMF_eq_top (h : ¬μ.support ⊆ ν.support) :
    InformationTheory.klDiv μ.toPMF.toMeasure ν.toPMF.toMeasure = ⊤ :=
  InformationTheory.klDiv_of_not_ac (mt Law.absolutelyContinuous_toPMF_iff.1 h)

theorem klAtMost_iff_klDiv_toPMF_le {c : ℝ} (nonneg : 0 ≤ c) :
    KLAtMost μ ν c ↔ InformationTheory.klDiv μ.toPMF.toMeasure ν.toPMF.toMeasure ≤ ENNReal.ofReal c := by
  by_cases h : μ.support ⊆ ν.support
  · rw [klDiv_toPMF h, ENNReal.ofReal_le_ofReal_iff nonneg]
    exact and_iff_right h
  · simp [KLAtMost, h, klDiv_toPMF_eq_top h]
