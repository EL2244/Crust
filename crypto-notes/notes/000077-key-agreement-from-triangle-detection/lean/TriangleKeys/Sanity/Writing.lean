import TriangleKeys.Definitions.Layouts
import TriangleKeys.Protocol.Field

/-!
# Nothing is lost in writing

`Written` does not ask that different objects be written differently. All the objects in the statements are, so Eve is
shown the whole transcript, a detector is shown the whole graph, and an algorithm has to produce the whole of its
result.
-/

namespace TriangleKeys
set_option synthInstance.maxSize 1024

variable {X Z : Type} [Written X] [Faithful X]

private theorem faithful_via {φ : Z → X} (injective : Function.Injective φ) : @Faithful Z (.via φ) :=
  letI := Written.via φ
  ⟨(Faithful.injective (X := X)).comp injective⟩

local instance faithful_option : Faithful (Option X) := ⟨by
  rintro (_ | x) (_ | y) <;> simp [write, List.replicate_succ, Faithful.injective.eq_iff]⟩

/-- The inputs and the answers of the worst-case problems. -/
theorem problems_written_faithfully :
    Faithful Prop ∧ (∀ n, Faithful (SimpleGraph (Fin n))) ∧ (∀ r s, Faithful (Matrix (Fin r) (Fin s) F2)) ∧
    ∀ P (Λ : Layout P), Faithful (Λ.Input F2) := by
  have answers : Faithful Prop := faithful_via fun p q => by by_cases p <;> by_cases q <;> simp [*]
  exact ⟨answers, fun _ => faithful_via fun _ _ => SimpleGraph.ext, fun _ _ => inferInstance, fun _ _ => inferInstance⟩

/-- The tables of Constructions 2.1 and 8.4, those from which cross terms are computed, and the cross terms. -/
theorem tables_written_faithfully :
    (∀ ℓ, Faithful (Matrices ℓ)) ∧ ∀ P (Λ : Layout P), Faithful (∀ f, Λ.Table f) ∧ Faithful (Λ.Input (𝕂 Λ.indexBits)) ∧
      Faithful ((∀ p, Λ.Block p) → Str Λ.indexBits → 𝕂 Λ.indexBits) :=
  ⟨fun _ => inferInstance, fun _ _ => ⟨inferInstance, inferInstance, inferInstance⟩⟩

/-- The addresses of their entries. So there are no ties in the order in which the entries are written. -/
theorem addresses_written_faithfully (P : Pattern) (Λ : Layout P) (f : Fin (P.h + 1)) :
    Faithful (P.A f) ∧ Faithful (∀ p : P.A f, Λ.Position p) ∧ Faithful (∀ p : P.A f, Λ.Vertex p) ∧ Faithful (∀ p, Λ.Block p) :=
  ⟨faithful_via Subtype.val_injective, inferInstance, inferInstance, inferInstance⟩

/-- What the parties produce and what Eve sees, the input and the output of an inverter, and the input of a test for `t` bits. -/
theorem protocols_written_faithfully (Tables : Type) [Written Tables] [Faithful Tables] (ℓ t : ℕ) :
    Faithful ((Instance Tables ℓ × (Place ℓ → 𝕂 ℓ)) × (Place ℓ → Str ℓ)) ∧ Faithful (Option (Place ℓ × Str ℓ) × F2) ∧
    Faithful (Transcript Tables ℓ) ∧ Faithful (Place ℓ → Str ℓ) ∧ Faithful (Instance Tables ℓ × 𝕂 ℓ) ∧ Faithful (Str ℓ) ∧
    Faithful (((Instance Tables ℓ × (Place ℓ → 𝕂 ℓ)) × (Fin t → Option (Place ℓ × Str ℓ))) × Str t) := by
  and_intros <;> infer_instance

end TriangleKeys
