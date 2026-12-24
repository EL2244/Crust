import ThreeXors.Background.Library
import ThreeXors.Definitions
import Foundations.Circuit.OnBits
import Foundations.Prob.Pairwise

/-! Two facts on reading bits by number from a string that consists of blocks. -/

open scoped Classical

set_option synthInstance.maxSize 4096
namespace LocalSamples
open Pke

variable {M : ℕ}

/-- In a string of M blocks of P bits, the index cP + i of bit i of block c is in range. -/
theorem index_in_block_lt {P : ℕ} (c : Fin M) {i : ℕ} (h : i < P) : c.1 * P + i < M * P := by
  have : (c.1 + 1) * P ≤ M * P := Nat.mul_le_mul_right _ c.2
  rw [Nat.add_mul] at this; omega

/-- At an index in range, `ThreeXors.nth` gives that bit of the string. -/
theorem working_nth_of_lt {k i : ℕ} (x : V k) (h : i < k) : @Eq F2 (ThreeXors.nth x i) (x ⟨i, h⟩) := dite_eq_left h

end LocalSamples
