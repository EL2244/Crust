import Shared.Probability.Measure.Calculus
import Shared.Probability.Measure.Product

/-!
# Statistical distance between probability measures

It is a metric, bounds the advantage of every randomized test, and does not grow under processing. This file also
relates a finite law to its measure.
-/

noncomputable section

open Set MeasureTheory
open ENNReal (ofReal)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace MeasureTheory.Measure

variable {μ ν ρ : Measure α} {s : Set α} {ε : ℝ}

protected theorem statDist_le (h : ∀ s, MeasurableSet s → |μ.real s - ν.real s| ≤ ε) : μ.statDist ν ≤ ε :=
  have : Nonempty {s : Set α // MeasurableSet s} := ⟨∅, .empty⟩
  ciSup_le fun s => h s s.2

protected theorem statDist_comm (μ ν : Measure α) : μ.statDist ν = ν.statDist μ := by simp only [Measure.statDist, abs_sub_comm]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

theorem abs_sub_le_statDist (hs : MeasurableSet s) : |μ.real s - ν.real s| ≤ μ.statDist ν := by
  refine le_ciSup (f := fun s : {s : Set α // MeasurableSet s} => |μ.real s - ν.real s|) ⟨1, forall_mem_range.2 fun t => ?_⟩ ⟨s, hs⟩
  exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

theorem statDist_le_of_sub_le (h : ∀ s, MeasurableSet s → μ.real s - ν.real s ≤ ε) : μ.statDist ν ≤ ε :=
  Measure.statDist_le fun s hs => abs_le.2
    ⟨by linarith [h _ hs.compl, probReal_compl_eq_one_sub (μ := μ) hs, probReal_compl_eq_one_sub (μ := ν) hs], h s hs⟩

protected theorem statDist_nonneg : 0 ≤ μ.statDist ν := (abs_nonneg _).trans (abs_sub_le_statDist .empty)

protected theorem statDist_le_one : μ.statDist ν ≤ 1 :=
  statDist_le_of_sub_le fun _ _ => (sub_le_self _ measureReal_nonneg).trans measureReal_le_one

@[simp] protected theorem statDist_self : μ.statDist μ = 0 := le_antisymm (Measure.statDist_le (by simp)) Measure.statDist_nonneg

variable (μ ν ρ) in
protected theorem statDist_triangle : μ.statDist ρ ≤ μ.statDist ν + ν.statDist ρ :=
  Measure.statDist_le fun _ hs => (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le_statDist hs) (abs_sub_le_statDist hs))

protected theorem statDist_map_le {f : α → β} (hf : Measurable f) : (μ.map f).statDist (ν.map f) ≤ μ.statDist ν :=
  Measure.statDist_le fun _ hs => by simpa only [map_measureReal_apply hf hs] using abs_sub_le_statDist (hf hs)

/-- A randomized test has no more advantage than the best event: compare its value with a uniform threshold. -/
theorem abs_integral_sub_le_statDist {f : α → ℝ} (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    |∫ a, f a ∂μ - ∫ a, f a ∂ν| ≤ μ.statDist ν := by
  have layers (μ : Measure α) [IsProbabilityMeasure μ] : ∫ a, f a ∂μ = ∫ t in Ioc 0 1, μ.real {a | t ≤ f a} :=
    (Integrable.of_bounded hf fun a => (abs_of_nonneg (h0 a)).trans_le (h1 a)).integral_eq_integral_Ioc_meas_le
      (.of_forall h0) (.of_forall h1)
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have int (μ : Measure α) [IsProbabilityMeasure μ] : IntegrableOn (fun t => μ.real {a | t ≤ f a}) (Ioc 0 1) :=
    Integrable.of_bounded (Antitone.measurable fun _ _ h => measureReal_mono fun _ => h.trans)
      fun _ => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  rw [layers μ, layers ν, ← integral_sub (int μ) (int ν)]
  exact abs_integral_le_const fun _ => abs_sub_le_statDist (hf measurableSet_Ici)

theorem measureReal_bind {κ : α → Measure β} [h : ∀ a, IsProbabilityMeasure (κ a)] (hκ : Measurable κ) {s : Set β}
    (hs : MeasurableSet s) : (μ.bind κ).real s = ∫ a, (κ a).real s ∂μ := by
  have := isProbabilityMeasure_bind (m := μ) hκ.aemeasurable (.of_forall h)
  simp only [← integral_indicator_one hs]
  exact integral_bind hκ (measurable_const.indicator hs) ((integrable_const 1).indicator hs)

/-- Close inputs and close random maps give close outputs. -/
protected theorem statDist_bind_le {κ η : α → Measure β} [∀ a, IsProbabilityMeasure (κ a)] [∀ a, IsProbabilityMeasure (η a)]
    (hκ : Measurable κ) (hη : Measurable η) {d : α → ℝ} (hd : Integrable d μ) (h : ∀ a, (κ a).statDist (η a) ≤ d a) :
    (μ.bind κ).statDist (ν.bind η) ≤ ∫ a, d a ∂μ + μ.statDist ν := by
  refine Measure.statDist_le fun s hs => ?_
  have test {κ : α → Measure β} (hκ : Measurable κ) : Measurable fun a => (κ a).real s := ((measurable_coe hs).comp hκ).ennreal_toReal
  have int {κ : α → Measure β} [∀ a, IsProbabilityMeasure (κ a)] (hκ : Measurable κ) : Integrable (fun a => (κ a).real s) μ :=
    .of_bounded (test hκ) fun _ => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  rw [measureReal_bind hκ hs, measureReal_bind hη hs]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_
    (abs_integral_sub_le_statDist (test hη) (fun _ => measureReal_nonneg) fun _ => measureReal_le_one))
  rw [← integral_sub (int hκ) (int hη)]
  exact abs_integral_le_of_abs_le hd fun a => (abs_sub_le_statDist hs).trans (h a)

protected theorem statDist_prod_le {μ' ν' : Measure β} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    (μ.prod μ').statDist (ν.prod ν') ≤ μ.statDist ν + μ'.statDist ν' := by
  rw [prod_def, prod_def]
  exact (Measure.statDist_bind_le Measurable.map_prodMk_left Measurable.map_prodMk_left (integrable_const (μ'.statDist ν'))
    fun _ => Measure.statDist_map_le measurable_prodMk_left).trans_eq (by simp [add_comm])

/-- The best test accepts where the likelihood ratio is at least 1. -/
theorem statDist_eq_of_density {g : α → ℝ} (mg : Measurable g) (h0 : ∀ a, 0 ≤ g a) (h : μ = ν.withDensity fun a => ofReal (g a)) :
    μ.statDist ν = μ.real {a | 1 ≤ g a} - ν.real {a | 1 ≤ g a} ∧ μ.statDist ν = (∫ a, |g a - 1| ∂ν) / 2 := by
  have best : MeasurableSet {a | 1 ≤ g a} := mg measurableSet_Ici
  have mass {s : Set α} (hs : MeasurableSet s) : μ.real s = ∫ a, s.indicator g a ∂ν := by rw [h, measureReal_withDensity mg h0 hs]
  have total : ∫ a, g a ∂ν = 1 := by simpa using (mass .univ).symm
  have hg : Integrable g ν := by_contra fun k => one_ne_zero (total.symm.trans (integral_undef k))
  have int := hg.sub' (integrable_const 1)
  have gain {s : Set α} (hs : MeasurableSet s) : μ.real s - ν.real s = ∫ a, s.indicator (fun a => g a - 1) a ∂ν := by
    rw [mass hs, ← integral_indicator_one hs, ← integral_sub (g := s.indicator 1) (hg.indicator hs) ((integrable_const 1).indicator hs)]
    exact integral_congr fun a => by by_cases k : a ∈ s <;> simp [k]
  have e : μ.statDist ν = μ.real {a | 1 ≤ g a} - ν.real {a | 1 ≤ g a} := by
    refine le_antisymm (statDist_le_of_sub_le fun s hs => ?_) ((le_abs_self _).trans (abs_sub_le_statDist best))
    rw [gain hs, gain best]
    refine integral_mono (int.indicator hs) (int.indicator best) fun a => ?_
    by_cases k : a ∈ s <;> by_cases l : 1 ≤ g a <;> simp [k, l]
    linarith
  have split (a : α) : |g a - 1| = 2 * {a | 1 ≤ g a}.indicator (fun a => g a - 1) a - (g a - 1) := by
    rcases le_or_gt 1 (g a) with l | l
    · simp [l, two_mul]
    · simp [l, abs_of_neg (sub_neg.2 l)]
  refine ⟨e, ?_⟩
  rw [integral_congr split, integral_sub ((int.indicator best).const_mul 2) int, integral_const_mul, ← gain best, ← e,
    integral_sub hg (integrable_const 1), total]
  simp

end MeasureTheory.Measure

/-! ## Finite laws as measures -/

namespace Law

theorem toMeasure_apply (μ : Law α) (s : Set α) : μ.toMeasure s = ∑ a ∈ μ.support, ofReal (μ.mass a) * Measure.dirac a s := by
  simp only [toMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]

instance isProbabilityMeasure_toMeasure (μ : Law α) : IsProbabilityMeasure μ.toMeasure :=
  ⟨by simp [toMeasure_apply, ← ENNReal.ofReal_sum_of_nonneg fun a _ => μ.mass_nonneg a, μ.sum_support_mass]⟩

theorem integrable_toMeasure (μ : Law α) {f : α → ℝ} (hf : Measurable f) : Integrable f μ.toMeasure :=
  integrable_finsetSum_measure.2 fun _ _ =>
    (integrable_dirac' hf.stronglyMeasurable enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral_toMeasure (μ : Law α) {f : α → ℝ} (hf : Measurable f) : ∫ a, f a ∂μ.toMeasure = μ.ex f := by
  rw [toMeasure, integral_finsetSum_measure (integrable_finsetSum_measure.1 (μ.integrable_toMeasure hf)), ex_eq_sum_support]
  simp only [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable, ENNReal.toReal_ofReal (μ.mass_nonneg _),
    smul_eq_mul]

theorem toMeasure_real (μ : Law α) {s : Set α} (hs : MeasurableSet s) : μ.toMeasure.real s = μ.pr (· ∈ s) := by
  rw [← integral_indicator_one hs, μ.integral_toMeasure (measurable_one.indicator hs)]
  exact congrArg μ.ex (funext fun a => by by_cases h : a ∈ s <;> simp [h])

end Law
