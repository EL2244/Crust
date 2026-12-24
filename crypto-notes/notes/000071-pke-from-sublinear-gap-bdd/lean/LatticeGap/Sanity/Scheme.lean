import LatticeGap.Gaussian.Floor
/-! # The noise of the scheme is what it is said to be -/
namespace LatticeGap
open MeasureTheory Real

/-- **`floorGaussian` is the integer part of a real Gaussian,** reduced modulo `N`: the two give each event the same
probability. -/
theorem floorGaussian_is_floor {N : ℕ} [NeZero N] (c : ℝ) {w : ℝ} (hw : 0 ≤ w) (E : ZMod N → Prop) :
    (floorGaussian N c w).pr E =
      (ProbabilityTheory.gaussianReal c (w ^ 2 / (2 * π)).toNNReal).real {z | E (⌊z⌋ : ℤ)} := by
  classical
  have measurable {f : ℝ → ℤ} (hf : Measurable f) : MeasurableSet {z | E (f z)} :=
    hf (t := {x : ℤ | E x}) trivial
  rw [gaussianReal_toNNReal, map_measureReal_apply (by fun_prop) (measurable (by fun_prop)), sqrt_div (sq_nonneg w),
    sqrt_sq hw, Law.pr_eq, ex_floorGaussian c hw]
  refine Eq.trans (integral_congr fun z => ?_)
    (integral_indicator_one (measurable (f := fun z => ⌊c + w / √(2 * π) * z⌋) (by fun_prop)))
  simp [Set.indicator_apply]

end LatticeGap
