import Mathlib

/-! # On finitely many indices, a sequence is given by a list -/

namespace WordEquations

theorem getD_table {β : Type} (x : ℕ → β) (default : β) {used : List ℕ} {i : ℕ} (hi : i ∈ used) :
    ((List.range (used.sum + 1)).map x).getD i default = x i := by
  have : i < used.sum + 1 := Nat.lt_succ_of_le (List.single_le_sum (by simp) i hi)
  simp [this]

end WordEquations
