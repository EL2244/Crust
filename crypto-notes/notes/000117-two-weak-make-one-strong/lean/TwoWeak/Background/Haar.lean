import TwoWeak.Background.Mean

/-!
# The Haar measure of a compact group

It is invariant on the right as well as on the left, because a right translate of it is again a Haar measure of mass 1.
-/

noncomputable section
namespace TwoWeak
open MeasureTheory
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {f : G → ℝ}

@[fun_prop]
theorem integrable_of_continuous {E : Type} [NormedAddCommGroup E] {f : G → E} {μ : Measure G} [IsFiniteMeasure μ]
    (continuous : Continuous f) : Integrable f μ :=
  continuous.integrable_of_hasCompactSupport (.of_compactSpace f)

variable [Group G] [IsTopologicalGroup G]

instance : IsProbabilityMeasure (haar G) := ⟨Measure.haarMeasure_self⟩

instance : (haar G).IsMulRightInvariant where
  map_mul_right_eq_self g :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem integral_haar_translate (f : G → ℝ) (a b : G) : ∫ g, f (a * g * b) ∂haar G = ∫ g, f g ∂haar G :=
  (integral_mul_left_eq_self (fun g => f (g * b)) a).trans (integral_mul_right_eq_self f b)

variable (G) in
theorem isInvariantMean_haar : IsInvariantMean fun f => ∫ g, f g ∂haar G where
  const c := by simp
  add hf hf' := integral_add (integrable_of_continuous hf) (integrable_of_continuous hf')
  const_mul := integral_const_mul
  mono hf hf' := integral_mono (integrable_of_continuous hf) (integrable_of_continuous hf')
  invariant _ := integral_haar_translate _

/-- A function that is close on average to each of its translates is as close to its mean. -/
theorem integral_abs_sub_integral_le (continuous : Continuous f) {c : ℝ} (steady : ∀ h, ∫ g, |f (g * h) - f g| ∂haar G ≤ c) :
    ∫ g, |f g - ∫ h, f h ∂haar G| ∂haar G ≤ c := by
  have jensen (g : G) : |f g - ∫ h, f h ∂haar G| ≤ ∫ h, |f (g * h) - f g| ∂haar G := by
    refine le_of_eq_of_le ?_ abs_integral_le_integral_abs
    rw [integral_sub (integrable_of_continuous (by fun_prop)) (integrable_const _), integral_mul_left_eq_self f, abs_sub_comm]
    simp
  have parametric : Continuous fun g => ∫ h, |f (g * h) - f g| ∂haar G :=
    continuousOn_univ.1 <| continuousOn_integral_of_compact_support isCompact_univ (by fun_prop) (by simp)
  calc _ ≤ ∫ g, ∫ h, |f (g * h) - f g| ∂haar G ∂haar G :=
        integral_mono (integrable_of_continuous (by fun_prop)) (integrable_of_continuous parametric) jensen
    _ = ∫ h, ∫ g, |f (g * h) - f g| ∂haar G ∂haar G :=
        integral_integral_swap_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    _ ≤ ∫ _, c ∂haar G :=
        integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) (integrable_const c) (.of_forall steady)
    _ = c := by simp

end TwoWeak
