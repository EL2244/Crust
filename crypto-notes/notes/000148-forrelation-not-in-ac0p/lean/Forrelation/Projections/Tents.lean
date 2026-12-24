import Forrelation.Background.Averaging

/-!
# Integrating one parameter at a time

The mean over three tents is an iterated integral, and the mean of a nonnegative function over one tent controls its integral
over any interval that stays away from the ends.
-/

namespace Forrelation.Projections
open MeasureTheory Function

variable {f f' : ℝ → ℝ}

theorem restrict_tent : tent.restrict (Set.Icc (-1) 1) = tent :=
  Measure.restrict_eq_self_of_ae_mem (ae_tent.mono fun _ => abs_le.1)

theorem integrable_tent (hf : Continuous f) : Integrable f tent := restrict_tent ▸ hf.integrableOn_Icc

/-- On `[-w, w]` the density of the tent is at least `1 - w`. -/
theorem window_le (hf : Continuous f) (nonneg : ∀ v, 0 ≤ f v) {a b s : ℝ} (w : ℝ) (hab : a ≤ b) (lower : -w ≤ a + s)
    (upper : b + s ≤ w) : (1 - w) * ∫ v in a..b, f (v + s) ≤ ∫ v, f v ∂tent := by
  have density : Measurable fun s : ℝ => max 0 (1 - |s|) := by fun_prop
  have integrable := (integrable_withDensity density (fun _ => le_max_left _ _) hf.measurable).1 (integrable_tent hf)
  rw [intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith), tent, integral_withDensity density (fun _ => le_max_left _ _) hf.measurable]
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Ioc (a + s) (b + s)) integrable
    (.of_forall fun v => mul_nonneg (le_max_left _ _) (nonneg v)))
  exact setIntegral_mono_on (hf.const_mul _).integrableOn_Ioc integrable.integrableOn measurableSet_Ioc fun v ⟨_, _⟩ =>
    mul_le_mul_of_nonneg_right (by grind) (nonneg v)

/-- The same for two functions, whose windows are shifted in opposite directions. -/
theorem windows_le (hf : Continuous f) (hf' : Continuous f') (nonneg : ∀ v, 0 ≤ f v) (nonneg' : ∀ v, 0 ≤ f' v) {a b s : ℝ}
    (hab : a ≤ b) (lower : |s| ≤ 1 / 2 + a) (upper : |s| ≤ 1 / 2 - b) :
    ∫ v in a..b, f (v + s) + f' (v + -s) ≤ 2 * (∫ v, f v ∂tent + ∫ v, f' v ∂tent) := by
  rw [abs_le] at lower upper
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  linarith [window_le hf nonneg (s := s) (1 / 2) hab (by linarith) (by linarith),
    window_le hf' nonneg' (s := -s) (1 / 2) hab (by linarith) (by linarith)]

theorem const_le_integral (hf : Continuous f) {a b c : ℝ} (hab : a ≤ b) (le : ∀ v ∈ Set.Icc a b, c ≤ f v) :
    (b - a) * c ≤ ∫ v in a..b, f v :=
  (intervalIntegral.integral_const c).ge.trans
    (intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) le)

@[fun_prop] theorem continuous_integral_tent {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous f.uncurry) : Continuous fun p => ∫ v, f p v ∂tent :=
  restrict_tent ▸ continuous_parametric_integral_of_continuous hf isCompact_Icc

theorem integral_tents {Φ : Params → ℝ} (hΦ : Continuous Φ) :
    ∫ s, Φ s ∂tents = ∫ y, ∫ z, ∫ x, Φ ![x, y, z] ∂tent ∂tent ∂tent := by
  have once : Continuous fun s : Params => ∫ x, Φ ![x, s 1, s 2] ∂tent := by fun_prop
  have twice : Continuous fun y => ∫ z, ∫ x, Φ ![x, y, z] ∂tent ∂tent := by fun_prop
  have first (s : Params) (x : ℝ) : update s 0 x = ![x, s 1, s 2] := funext fun k => by fin_cases k <;> rfl
  simp only [integral_pi_update 0 hΦ.measurable (integrable_tents hΦ), first]
  rw [integral_pi_update 2 once.measurable (integrable_tents once)]
  exact integral_pi_eval (μ := fun _ : Fin 3 => tent) 1 twice.measurable

end Forrelation.Projections
