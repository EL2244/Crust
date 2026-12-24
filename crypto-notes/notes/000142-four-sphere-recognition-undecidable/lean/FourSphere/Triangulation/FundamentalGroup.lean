import FourSphere.Triangulation
import FourSphere.Homotopy
import FourSphere.Groups.Basic

/-!
# Triangulating does not change the fundamental group

The manifolds are built as semilinear sets, and the knots in `ℝ⁴`. Here we pass their groups on to the triangulated
manifolds, and to the knots in `S⁴`, that the statements speak of.
-/
namespace FourSphere

open Set Metric
open scoped ContinuousMap

variable {G : Type} [Group G]

/-- A complex is homotopy equivalent to any set that it triangulates. -/
noncomputable def PLHomeomorphic.homotopyEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
    {K : SimplicialComplex} {X : Set E} (h : PLHomeomorphic K.space X) : K.space ≃ₕ X :=
  (h.nonempty_homeomorph K.isFiniteDimensional (.of_coords X)).some.toHomotopyEquiv

/-- The fundamental group of a triangulated manifold is finitely generated. -/
theorem TriangulatedManifold.fg {n : ℕ} (N : TriangulatedManifold n) (m : Marking N.1.space G) : Group.FG G := by
  obtain ⟨d, X, hX, -, model, -⟩ := N.exists_model
  exact (model.homotopyEquiv.symm.nonempty_marking m).some.fg hX

/-- A copy, in a chart of `S⁴`, of a knot in `ℝ⁴` has the same group. -/
theorem IsFramed.marking_complement {S : Unit → R 3 × R 2 → R 4} {K : PlacedPair} (framed : IsFramed univ S)
    (m : Marking (core S)ᶜ G) (copy : ∃ (r : ℝ) (χ : R 4 → ℕ → ℝ),
      IsOpenEmb χ (ball 0 r) (standardSphere 4) ∧ core S ⊆ ball 0 r ∧ K.knot = χ '' core S) :
    Nonempty (Marking K.complement G) := by
  obtain ⟨r, χ, chart, inside, eq⟩ := copy
  have pos : 0 < r := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 (inside ⟨(), fun _ => 1, by simp, rfl⟩))
  rw [PlacedPair.complement, eq]
  exact (isSimplyConnected_standardSphere (by norm_num)).nonempty_marking_diff_local pos chart framed.isCompact_core
    inside m

theorem Marking.containsFreeGroup {E : Type} [TopologicalSpace E] {X : Set E} (m : Marking X G)
    (free : ContainsFreeGroup G) : ∃ x, ContainsFreeGroup (FundamentalGroup X x) :=
  let ⟨x, hx⟩ := m.nonempty
  ⟨⟨x, hx⟩, free.of_mulEquiv (m.equiv _).symm⟩

end FourSphere
