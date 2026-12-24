import ShannonKEM.Background.MatrixForm
import ShannonKEM.Background.NoiseBits
/-! This file numbers the entries of an `n` by `m` matrix in reading order, that is, row by row:
`pr` and `rp` are short for the two directions of Mathlib's `finProdFinEquiv`.
The theorem `fold_at` shows that an entry of the reshaped matrix `fold y` equals an entry of `y`
whenever the two have the same index in reading order. -/
noncomputable section
namespace ShannonKEM.Basic
open Classical Counting Sum
variable {P : Shape} {n m n' m' G l t t' Q k1 k2 lg lm : ℕ} {κ α β : Type}
/-- Entries with the same index in reading order are equal. -/
theorem fold_at (y : Table (Fin n) (Fin m)) {i : Fin n'} {c : Fin m'} (i0 : Fin n) (c0 : Fin m) (h : i * m' + c = i0 * m + c0) : fold y i c = y i0 c0 := by
  have a : (i * m' + c) / m = i0 := by rw [h, Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt c0.2), Nat.div_eq_of_lt c0.2, Nat.add_zero]
  have b : (i * m' + c) % m = c0 := by rw [h, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c0.2]
  rw [fold, dite_eq_left ⟨a ▸ i0.2, b ▸ c0.2⟩]
  exact congr (congrArg y (Fin.ext a)) (Fin.ext b)
/-- The index of an entry in reading order. -/
def pr (p : Fin n × Fin m) : Fin (n * m) := finProdFinEquiv p
/-- The row and the column of the entry with a given index. -/
def rp (c : Fin (n * m)) : Fin n × Fin m := finProdFinEquiv.symm c
theorem pr_val (i : Fin n) (c : Fin m) : (pr (i, c)).1 = i * m + c := by simp [pr, add_comm, mul_comm]
theorem pr_rp (c : Fin (n * m)) : pr (rp c) = c := finProdFinEquiv.apply_symm_apply c
theorem rp_pr (p : Fin n × Fin m) : rp (pr p) = p := finProdFinEquiv.symm_apply_apply p
end ShannonKEM.Basic
