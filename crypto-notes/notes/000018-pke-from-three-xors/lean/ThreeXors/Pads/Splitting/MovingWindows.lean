import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Prob.Plant
import Foundations.Prob.Rare

/-! # Windows that move with the point

Definition 18.16. A rule (`IsRule`) assigns to each point pairwise disjoint windows inside a given set, and reads only
given coordinates of the point. A function is blind to such a window (`Free`) if changing a point inside its own window
leaves the value unchanged. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Node

open Finset Pke.Keys

variable {X : Type}

/-- The value of `φ` is determined by the coordinates in `R`. -/
def Reads {α : Type} (R : Finset X) (φ : (X → F2) → α) : Prop := ∀ x x', (∀ c ∈ R, x c = x' c) → φ x = φ x'

/-- `T` is blind to the moving window `D`: changing `x` inside `D x` does not change `T x`. -/
def Free {α : Type} (D : (X → F2) → Finset X) (T : (X → F2) → α) : Prop :=
  ∀ x x', (∀ c ∉ D x, x c = x' c) → T x = T x'

/-- For a window that does not move, this is blindness in the usual sense. -/
theorem free_const {W : Finset X} {T : Table X} : Free (fun _ => W) T ↔ T ∈ Bl W := .rfl

theorem Free.comp {α β : Type} {D : (X → F2) → Finset X} {T : (X → F2) → α} (h : Free D T) (φ : α → β) :
    Free D fun x => φ (T x) := fun x x' e => congrArg φ (h x x' e)

/-- A rule on `(R, G)` (Definition 18.16): pairwise disjoint windows inside `G`, determined by the coordinates of the
point in `R`. That `R` and `G` are disjoint is assumed separately. -/
structure IsRule {L : Type} (R G : Finset X) (D : L → (X → F2) → Finset X) : Prop where
  reads : ∀ l, Reads R (D l)
  subset : ∀ l x, D l x ⊆ G
  disjoint : ∀ x l l', l ≠ l' → Disjoint (D l x) (D l' x)

end Pke.BiasedNoise.Node
