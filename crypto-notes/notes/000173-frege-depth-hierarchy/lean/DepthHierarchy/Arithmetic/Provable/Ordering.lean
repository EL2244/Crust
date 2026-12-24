import DepthHierarchy.Arithmetic.Provable.Induction
import DepthHierarchy.Arithmetic.Provable.Uniform
/-!
# T²₂(α) refutes the ordering principle

The points are eliminated one at a time. The paper starts from the largest point, and this proof from the smallest.
-/
namespace DepthHierarchy.Arithmetic.Provable
variable {M : Type} [Numbers M] {α : M → Prop}

/-- A clause may be used in the form that it had before it was split. -/
theorem unsplit (T : Induction 1 α) {name m : M} {ℓ : M → M} (sat : ∀ C, Split name m ℓ C → ClauseTrue α C) :
    ∃ j < m, IsTrue α (ℓ j) := by
  by_contra none
  have first : ¬α (pair 0 name) := by simpa [clauseTrue_iff, isTrue_literal] using sat _ (.inl rfl)
  have last : α (pair m name) := by simpa [clauseTrue_iff, isTrue_literal] using sat _ (.inr (.inr rfl))
  have step (j) (hj : j < m) (h : ¬α (pair j name)) : ¬α (pair (j + 1) name) := by
    have : ¬IsTrue α (ℓ j) := fun h => none ⟨j, hj, h⟩
    simpa [clauseTrue_iff, isTrue_literal, h, this] using sat _ (.inr (.inl ⟨j, hj, rfl⟩))
  exact sigma_induction_to T (fun _ _ α v j => ¬α (pair j (v 1))) ![m, name] (by intro _ _ _; definable) first step last

/-- Every point is preceded by one of the points from `j` on. This is Πᵇ₂(α). -/
def PrecededFrom (α : M → Prop) (a j : M) : Prop := ∀ y < a, ∃ x < a, j ≤ x ∧ α (precedes x y)

theorem refutes_orderings : Refutes 2 orderings := by
  intro M _ α T a pos sat
  have irreflexive (x) (hx : x < a) : ¬α (precedes x x) := by
    simpa [clauseTrue_iff, isTrue_literal] using sat _ ⟨x, hx, .inl rfl⟩
  have transitive {x y z} (hx : x < a) (hy : y < a) (hz : z < a) (h : α (precedes x y)) (h' : α (precedes y z)) :
      α (precedes x z) := by
    simpa [clauseTrue_iff, isTrue_literal, h, h'] using sat _ ⟨x, hx, .inr (.inl ⟨y, hy, z, hz, rfl⟩)⟩
  have start : PrecededFrom α a 0 := fun y hy => by
    obtain ⟨x, hx, h⟩ := unsplit (T.mono (by omega)) fun C hC => sat C ⟨y, hy, .inr (.inr hC)⟩
    exact ⟨x, hx, zero_le, by simpa [isTrue_literal] using h⟩
  -- If the point `j` itself precedes `y`, then so does the later point that precedes `j`.
  have step (j) (hj : j < a) (ih : PrecededFrom α a j) : PrecededFrom α a (j + 1) := fun y hy => by
    obtain ⟨x, hx, le, h⟩ := ih y hy
    by_cases same : j = x
    · subst same
      obtain ⟨x, hx, le, h'⟩ := ih j hj
      exact ⟨x, hx, add_one_le_iff.2 (le.lt_of_ne (by rintro rfl; exact irreflexive j hj h')), transitive hx hj hy h' h⟩
    · exact ⟨x, hx, add_one_le_iff.2 (le.lt_of_ne same), h⟩
  have finish : PrecededFrom α a a := by
    refine pi_induction_to T (fun _ _ α v j => PrecededFrom α (v 0) j) ![a] (fun _ _ _ => ?_) start step
    simp only [PrecededFrom, precedes]
    definable
  obtain ⟨x, hx, le, -⟩ := finish 0 pos
  exact hx.not_ge le

end DepthHierarchy.Arithmetic.Provable
