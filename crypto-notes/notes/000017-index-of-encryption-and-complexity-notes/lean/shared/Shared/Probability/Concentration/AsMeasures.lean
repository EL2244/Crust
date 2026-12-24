import Shared.Probability.PMF
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Martingale

/-!
# Covariance, conditional expectation and martingales, in terms of measures

The elementary notions for a `Law` agree with Mathlib's notions for the corresponding measure.
-/

noncomputable section

open Function MeasureTheory

variable {Ω β : Type*} {B : ℕ → Type*} {F : ∀ i, Ω → B i}

private theorem stronglyMeasurable_iff {g : Ω → ℝ} {Y : Ω → β} :
    StronglyMeasurable[MeasurableSpace.comap Y ⊤] g ↔ FactorsThrough g Y := by
  refine ⟨fun h a b e => ?_, fun h => Measurable.stronglyMeasurable fun s _ => ⟨Y '' (g ⁻¹' s), trivial, ?_⟩⟩
  · obtain ⟨t, -, ht⟩ := h.measurable (measurableSet_singleton (g b))
    have mem (ω : Ω) : Y ω ∈ t ↔ g ω = g b := Set.ext_iff.1 ht ω
    rw [← mem, e, mem]
  · exact Set.ext fun a => ⟨fun ⟨b, (hb : g b ∈ s), e⟩ => (h e ▸ hb : g a ∈ s), fun ha => ⟨a, ha, rfl⟩⟩

variable [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- The σ-algebras that the histories `F i` generate. -/
def IsHistory.toFiltration (h : IsHistory F) : Filtration ℕ mΩ where
  seq i := MeasurableSpace.comap (F i) ⊤
  mono' i j le := by
    rintro _ ⟨s, -, rfl⟩
    exact ⟨F j '' (F i ⁻¹' s), trivial, Set.ext fun a =>
      ⟨fun ⟨b, (hb : F i b ∈ s), e⟩ => (h.of_le le e ▸ hb : F i a ∈ s), fun ha => ⟨a, ha, rfl⟩⟩⟩
  le' _ _ _ := .of_discrete

namespace Law

variable (μ : Law Ω)

private theorem ae_iff_support {p : Ω → Prop} : (∀ᵐ ω ∂μ.toPMF.toMeasure, p ω) ↔ ∀ ω ∈ μ.support, p ω := by
  rw [ae_iff, ← measureReal_eq_zero_iff, toPMF_toMeasure_real, pr_eq_zero_iff]
  simp

private theorem integrable (φ : Ω → ℝ) : Integrable φ μ.toPMF.toMeasure :=
  (Integrable.of_integral_ne_zero (f := fun a => |φ a| + 1)
    ((μ.integral_toPMF _).trans_ne (μ.ex_pos fun _ => by positivity).ne')).mono'
    Measurable.of_discrete.aestronglyMeasurable (.of_forall fun _ => by simp)

theorem covariance_eq_covariance (X Y : Ω → ℝ) :
    μ.covariance X Y = ProbabilityTheory.covariance X Y μ.toPMF.toMeasure := by
  simp only [ProbabilityTheory.covariance, integral_toPMF, covariance]

theorem variance_eq_variance (X : Ω → ℝ) : μ.variance X = ProbabilityTheory.variance X μ.toPMF.toMeasure := by
  rw [← covariance_self, covariance_eq_covariance, ProbabilityTheory.covariance_self Measurable.of_discrete.aemeasurable]

theorem condEx_ae_eq_condExp (X : Ω → ℝ) (Y : Ω → β) :
    μ.condEx X Y =ᵐ[μ.toPMF.toMeasure] condExp (MeasurableSpace.comap Y ⊤) μ.toPMF.toMeasure X := by
  classical
  refine ae_eq_condExp_of_forall_setIntegral_eq (fun _ _ => .of_discrete) (μ.integrable X)
    (fun _ _ _ => (μ.integrable _).integrableOn) ?_
    (stronglyMeasurable_iff.2 (μ.condEx_factorsThrough X Y)).aestronglyMeasurable
  rintro _ ⟨s, -, rfl⟩ -
  rw [← integral_indicator .of_discrete, ← integral_indicator .of_discrete, integral_toPMF, integral_toPMF]
  have indicator (φ : Ω → ℝ) : (Y ⁻¹' s).indicator φ = fun ω => (if Y ω ∈ s then 1 else 0) * φ ω :=
    funext fun ω => by by_cases h : Y ω ∈ s <;> simp [h]
  rw [indicator, indicator]
  exact μ.ex_mul_condEx (fun _ _ e => by simp only [e]) X

/-- A process is a martingale up to every time exactly when it is a martingale in Mathlib's sense. -/
theorem forall_martingale_iff (hF : IsHistory F) (M : ℕ → Ω → ℝ) :
    (∀ n, μ.Martingale F M n) ↔ MeasureTheory.Martingale M hF.toFiltration μ.toPMF.toMeasure :=
  ⟨fun h => martingale_nat (fun i => stronglyMeasurable_iff.2 ((h i).known i le_rfl)) (fun _ => μ.integrable _) fun i =>
      Filter.EventuallyEq.trans (μ.ae_iff_support.2 fun ω hω => ((h (i + 1)).step i i.lt_succ_self ω hω).symm)
        (μ.condEx_ae_eq_condExp (M (i + 1)) (F i)),
    fun h _ => ⟨hF, fun i _ => stronglyMeasurable_iff.1 (h.stronglyMeasurable i), fun i _ =>
      μ.ae_iff_support.1 ((μ.condEx_ae_eq_condExp (M (i + 1)) (F i)).trans (h.condExp_ae_eq i.le_succ))⟩⟩

end Law
