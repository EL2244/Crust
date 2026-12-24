import Shared.Probability.MarkovChain
import Shared.Probability.PMF

/-!
# Stationary and reversible laws, in terms of Mathlib's kernels

A chain `K` on a countable type is a Markov kernel. `IsStationary` is invariance under that kernel, and detailed balance
is its reversibility.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Law

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] {π : Law α} {K : α → Law α}

/-- The kernel of a chain. -/
def chainKernel (K : α → Law α) : Kernel α α := .ofFunOfCountable fun x => (K x).toPMF.toMeasure

theorem chainKernel_apply (K : α → Law α) (x : α) : chainKernel K x = (K x).toPMF.toMeasure := rfl

theorem bind_chainKernel (μ : Law α) (K : α → Law α) :
    μ.toPMF.toMeasure.bind (chainKernel K) = (μ.bind K).toPMF.toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_countable', toPMF_bind, PMF.toMeasure_bind_apply _ _ _ hs]
  exact tsum_congr fun x => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), chainKernel_apply, mul_comm]

theorem isStationary_iff_invariant : π.IsStationary K ↔ (chainKernel K).Invariant π.toPMF.toMeasure := by
  rw [Kernel.Invariant, bind_chainKernel, PMF.toMeasure_inj, toPMF_injective.eq_iff, IsStationary]

theorem isReversible_iff_kernel : π.IsReversible K ↔ (chainKernel K).IsReversible π.toPMF.toMeasure := by
  have point (μ : Law α) (x : α) : μ.toPMF.toMeasure {x} = ENNReal.ofReal (μ.mass x) :=
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)
  have edge (x y : α) : chainKernel K x {y} * π.toPMF.toMeasure {x} = ENNReal.ofReal (π.mass x * (K x).mass y) := by
    rw [chainKernel_apply, point, point, ENNReal.ofReal_mul (π.mass_nonneg x), mul_comm]
  have flow (A B : Set α) : ∫⁻ x in A, chainKernel K x B ∂π.toPMF.toMeasure =
      ∑' (x : A) (y : B), ENNReal.ofReal (π.mass x * (K x).mass y) := by
    rw [lintegral_countable _ A.to_countable]
    refine tsum_congr fun x => ?_
    rw [← setLIntegral_one B, lintegral_countable _ B.to_countable, ← ENNReal.tsum_mul_right]
    simp only [one_mul, edge]
  refine ⟨fun h A B _ _ => ?_, fun h x y => ?_⟩
  · rw [flow, flow, ENNReal.tsum_comm]
    exact tsum_congr fun y => tsum_congr fun x => by rw [h x y]
  · have e := h (measurableSet_singleton x) (measurableSet_singleton y)
    rwa [lintegral_singleton, lintegral_singleton, edge, edge, ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))] at e

end Law
