import FiveNGates.Background.Indicator
import Shared.Probability.Measure.Integral

/-! # The law of a random variable with finitely many values -/

noncomputable section

namespace FiveNGates

open MeasureTheory

variable {Ω β : Type} [MeasurableSpace Ω] (P : Measure Ω)

theorem integral_ind {p : Ω → Prop} (h : Measurable p) : ∫ ω, ind (p ω) ∂P = P.real {ω | p ω} := by
  classical
  simp only [ind_eq_ite, integral_ite_one h.setOf]

variable [IsProbabilityMeasure P] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] {X : Ω → β}
  (measurable : Measurable X)

/-- The distribution of `X` under `P`. -/
def lawOf : Law β where
  ex φ := ∫ ω, φ (X ω) ∂P
  isAverage := by
    have := Fintype.ofFinite β
    exact ⟨β, this, fun b => (P.map X).real {b}, id, fun _ => measureReal_nonneg, by simp,
      fun φ => (integral_map measurable.aemeasurable .of_discrete).symm.trans (integral_fintype .of_finite)⟩

theorem pr_lawOf (E : β → Prop) : (lawOf P measurable).pr E = P.real {ω | E (X ω)} :=
  integral_ind P (.comp (g := E) .of_discrete measurable)

theorem ofReal_ex_lawOf {φ : β → ℝ} (nonneg : ∀ b, 0 ≤ φ b) :
    .ofReal ((lawOf P measurable).ex φ) = ∫⁻ ω, .ofReal (φ (X ω)) ∂P :=
  (Integrable.comp_measurable (g := φ) .of_finite measurable).ofReal_integral fun _ => nonneg _

theorem exists_of_mem_support_lawOf {b : β} (h : b ∈ (lawOf P measurable).support) : ∃ ω, X ω = b := by
  by_contra! none
  exact Law.mem_support.1 h (by simp [Law.mass_def, pr_lawOf, none])

end FiveNGates
