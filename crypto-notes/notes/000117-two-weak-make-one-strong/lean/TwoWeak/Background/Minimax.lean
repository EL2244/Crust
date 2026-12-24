import Mathlib

/-! # A consequence of Sion's minimax theorem -/

namespace TwoWeak
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Let `F` be a convex set of continuous concave functions on a compact convex set. If each of them is nonnegative at some point,
then all of them are nonnegative at one point. -/
theorem exists_forall_nonneg {C : Set E} {F : Set (E → ℝ)} (nonempty : C.Nonempty) (compact : IsCompact C) (convex : Convex ℝ C)
    (mixtures : Convex ℝ F) (continuous : ∀ f ∈ F, Continuous f) (concave : ∀ f ∈ F, ConcaveOn ℝ C f)
    (each : ∀ f ∈ F, ∃ x ∈ C, 0 ≤ f x) : ∃ x ∈ C, ∀ f ∈ F, 0 ≤ f x := by
  by_contra! none
  -- By compactness, finitely many functions are enough to exclude every point.
  obtain ⟨I, inside, finite, cover⟩ := compact.elim_finite_subcover_image (b := F) (c := fun f => {x | f x < 0})
    (fun f hf => isOpen_lt (continuous f hf) continuous_const) (by simpa [Set.subset_def] using none)
  -- By the minimax theorem, one mixture of them excludes every point.
  obtain ⟨f, hf, negative⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := fun x (f : E → ℝ) => -f x) (t := 0) nonempty compact
    (fun f hf => (continuous f hf).neg.continuousOn.lowerSemicontinuousOn) (fun f hf => (concave f hf).neg.quasiconvexOn) mixtures
    (fun x _ => (continuous_apply x).neg.continuousOn.upperSemicontinuousOn)
    (fun x _ => ((LinearMap.proj x).convexOn mixtures).neg.quasiconcaveOn) convex finite inside
    (by simpa [Set.subset_def] using cover)
  obtain ⟨x, hx, nonneg⟩ := each f hf
  linarith [negative x hx]

end TwoWeak
