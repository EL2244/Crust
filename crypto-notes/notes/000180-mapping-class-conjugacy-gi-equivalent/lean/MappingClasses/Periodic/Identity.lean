import MappingClasses.Periodic.Classification

/-!
# The classification of surfaces

The identity has no centres of rotation, and all its punctures have the same rotation type. So Lemma 7.3 for the
identity says that a surface is determined by its Euler characteristic and its number of punctures.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

theorem Triangulation.invariants_one (T : Triangulation) : T.invariants 1 = (T.size, [0]) := by
  simp [invariants, order, orderMod, centres_eq_zero]

theorem Triangulation.rotationType_one (T : Triangulation) (x : Cusp) : T.rotationType 1 x = (1, 0) := by
  obtain ⟨y, edge⟩ := exists_farey x
  refine HasRotationType.rotationType_eq ⟨⟨⟨one_pos, rfl⟩, fun _ h => h.1⟩, le_rfl, one_pos, 1, one_mem _, ?_⟩ (.one T)
  simpa using Turns.of_pow_apply (.one T) (p := x) rfl edge.ne.symm one_pos (k := 0) rfl

/-- If two surfaces have the same Euler characteristic, then every bijection between their punctures is induced by a
mapping class. -/
theorem exists_isLift_of_size_eq {T T' : Triangulation} {ω : ℕ → ℕ} (size : T.size = T'.size)
    (hω : Set.BijOn ω (Set.range T.puncture) (Set.range T'.puncture)) :
    ∃ φ, IsLift T T' φ ∧ ∀ x, T'.puncture (φ x) = ω (T.puncture x) := by
  have periodic (T : Triangulation) : T.IsPeriodic 1 := ⟨1, one_pos, one_mem _⟩
  obtain ⟨φ, hφ, induces⟩ := (exists_conjugates_iff_of_isPeriodic (.one T) (.one T') (periodic T) (periodic T') hω).2
    ⟨by rw [invariants_one, invariants_one, size], fun x x' eq => ⟨eq, by rw [rotationType_one, rotationType_one]⟩⟩
  exact ⟨φ, hφ.isLift, induces⟩

end MappingClasses
