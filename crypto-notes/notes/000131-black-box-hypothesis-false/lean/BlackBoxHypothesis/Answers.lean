import Shared.Complexity.Classes.Oracle

/-! # Two facts about the answers that an oracle algorithm receives -/

namespace BlackBoxHypothesis

open Complexity

variable {X Q R Z : Type} (M : OracleAlgorithm X Q R Z)

theorem take_answers (O : Q → R) (x : X) {i k : ℕ} (le : i ≤ k) : (M.answers O x k).take i = M.answers O x i := by
  induction k, le using Nat.le_induction with
  | base => exact List.take_of_length_le (by simp)
  | succ k le ih => rw [OracleAlgorithm.answers, List.take_append_of_le_length (by simpa), ih]

/-- Two oracles that agree on the questions asked give the same answers. -/
theorem answers_congr {O O' : Q → R} (x : X) (k : ℕ)
    (agree : ∀ i < k, O' (M.query x (M.answers O x i)) = O (M.query x (M.answers O x i))) :
    M.answers O' x k = M.answers O x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [OracleAlgorithm.answers, ih fun i lt => agree i (by omega), agree k k.lt_succ_self]

end BlackBoxHypothesis
