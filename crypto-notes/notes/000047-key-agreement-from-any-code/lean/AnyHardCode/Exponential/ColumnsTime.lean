import AnyHardCode.Codes.Time
import AnyHardCode.Exponential.Columns
import Shared.Complexity.PermGroups.Action

/-! # Sets of columns in polynomial time -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Finite (F a)] [∀ a, Coded (F a)] {n : α → ℕ}

@[ptime] theorem ptime_wordsOn {U : ∀ a, Finset (Fin (n a))} (hF : PRing e F) (hn : PTime e n) (hU : PTime e U) :
    PTime e fun a => (wordsOn (U a) : Code (F a) (n a)) := by
  obtain ⟨_, _, _⟩ := id hF
  refine Submodule.ptime_of_spanning (g := fun a (i : U a) => Pi.single i.1 1) hF (.fin hn) (by polytime) fun a => ?_
  simp [wordsOn, Pi.spanSubset, Set.image_eq_range]

@[ptime] theorem Mask.ptime_movePoint {s t : ∀ a, Point (F a) (n a)} (hF : PRing e F) (hn : PTime e n) (hs : PTime e s)
    (ht : PTime e t) : PTime e fun a => movePoint (s a) (t a) := by
  unfold movePoint
  polytime

end AnyHardCode
