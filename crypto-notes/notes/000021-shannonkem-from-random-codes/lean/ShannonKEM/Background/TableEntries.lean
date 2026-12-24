import ShannonKEM.GeneralForm.OracleCircuits
import ShannonKEM.Background.BinomialTail
/-! This file proves two facts about numbering the entries of a table with `n` rows and `m` columns,
where the entry in row `i` and column `c` has index `i * m + c`. Every index is less than `n * m`
(`cell_lt`), and the index determines both the row and the column (`cell_inj`). -/
noncomputable section
namespace ShannonKEM
open Classical Counting
variable {n m L lg lm : ℕ}
theorem cell_lt (i : Fin n) (c : Fin m) : i * m + c < n * m := by
  have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)
  rw [Nat.succ_mul] at this; omega
theorem cell_inj {i i' : ℕ} {c c' : Fin m} (h : i * m + c = i' * m + c') : i = i' ∧ c = c' := by
  have a := congrArg (· % m) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2, Nat.mod_eq_of_lt c'.2] at a
  exact ⟨Nat.eq_of_mul_eq_mul_right (show 0 < m by omega) (by omega), Fin.ext a⟩
end ShannonKEM
