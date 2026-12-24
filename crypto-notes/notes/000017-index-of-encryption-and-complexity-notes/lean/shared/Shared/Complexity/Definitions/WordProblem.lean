import Mathlib

/-! # The word problem of a group presentation -/

namespace Complexity

/-- The words that equal 1 in the group with the generators `α` and the finitely many relators `R`. The letter
`(x, true)` is `x`, and `(x, false)` is `x⁻¹`. -/
def wordProblem {α : Type} (R : List (List (α × Bool))) : Set (List (α × Bool)) :=
  {w | PresentedGroup.mk (FreeGroup.mk '' {r | r ∈ R}) (FreeGroup.mk w) = 1}

end Complexity
