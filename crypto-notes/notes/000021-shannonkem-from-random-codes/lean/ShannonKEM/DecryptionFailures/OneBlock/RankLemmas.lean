import ShannonKEM.DecryptionFailures.PackedTables.ChecksAreSound
import ShannonKEM.DecryptionFailures.OneBlock.TieBreaking
/-! This file proves three elementary lemmas for the bounds on one inner block. The main one,
`Checks.fin`, turns a scaled bound `p * A ≤ a` into `p ≤ T / S`, given that `A` and `S` are positive
and that `a * S ≤ T * A` in the natural numbers. The others say that a list lookup at a valid index
returns the same member of the list for every default value, and that a probability is at most 1. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics Checks
theorem Checks.fin {p : ℚ} {A a S T : ℕ} (A0 : 0 < A) (S0 : 0 < S) (e : p * A ≤ a) (c : a * S ≤ T * A) : p ≤ (T : ℚ) / S := by
  have S1 : (0 : ℚ) < S := Rat.natCast_pos.2 S0
  have c := Rat.natCast_le_natCast.2 c
  rw [Rat.natCast_mul, Rat.natCast_mul] at c
  refine Rat.le_of_mul_le_mul_right (Rat.le_of_mul_le_mul_right (Rat.le_trans (le_of_eq ?_) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt S1)) ?_)) (Rat.natCast_pos.2 A0)) S1
  · rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm (S : ℚ)]
  · rwa [Rat.div_mul_cancel (Rat.ne_of_gt S1)]
theorem Checks.mem {α : Type} {l : List α} {k : ℕ} (q : k < l.length) : ∃ p ∈ l, ∀ a, l.getD k a = p := ⟨l[k], List.getElem_mem q, fun _ => by simp [q]⟩
theorem Checks.pr1 {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : Pr E ≤ 1 := avg_le_const fun _ => ind_le_one _
end ShannonKEM.ReedSolomon
