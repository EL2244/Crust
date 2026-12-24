import Mathlib
import Shared.Complexity.Math.Counting
/-!
# Subsets of bounded size
-/
namespace RandomFrege
open Finset
variable {α : Type}

/-- The subsets of `T` with at most `s` elements. -/
def subsetsUpTo (s : ℕ) (T : Finset α) : Finset (Finset α) := {B ∈ T.powerset | #B ≤ s}

@[simp] theorem mem_subsetsUpTo {s : ℕ} {T B : Finset α} : B ∈ subsetsUpTo s T ↔ B ⊆ T ∧ #B ≤ s := by
  simp [subsetsUpTo]

theorem card_subsetsUpTo_le (s : ℕ) (T : Finset α) : #(subsetsUpTo s T) ≤ (#T + 1) ^ s := by
  classical
  exact Complexity.card_filter_powerset_card_le T s

end RandomFrege
