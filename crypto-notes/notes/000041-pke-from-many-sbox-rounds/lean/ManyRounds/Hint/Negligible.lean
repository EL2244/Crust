import ManyRounds.Hint.Slots

/-! # The length of the seeds, and two kinds of small probability -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R c k : ℕ}

theorem seedLength_le_words : seedLength R D u ≤ 4 ^ u :=
  (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)).trans (Nat.pow_le_pow_left (by decide) u)

/-- If the words are made longer by a constant factor, then the seeds exceed any given power of the former N. -/
theorem exists_pow_le_seedLength (R D g : ℕ) : ∃ a > 0, ∀ v, (4 ^ v) ^ g ≤ seedLength R D (a * v) := by
  have pos : 0 < 100 * gap R D ^ (R + 1) := Nat.mul_pos (by decide) (Nat.pow_pos gap_pos)
  refine ⟨100 * gap R D ^ (R + 1) * (2 * (g + 1)), Nat.mul_pos pos (by omega), fun v => ?_⟩
  rw [seedLength, Nat.mul_assoc _ _ v, Nat.mul_div_cancel_left _ pos, Nat.mul_right_comm, pow_mul, pow_mul]
  exact Nat.pow_le_pow_right (by positivity) g.le_succ

variable (large : Large R D u)
include large

theorem Large.mul_u_le : 100 * u ≤ seedLength R D u :=
  ((Nat.mul_le_mul_right u gap_ge).trans (Nat.le_self_pow (by decide) _)).trans large.logarithms

/-- A constant number of coincidences in the field are unlikely. -/
theorem Large.div_field_le (constant : c ≤ D ^ 3) : (c / 2 ^ u : ℝ) ≤ 1 / seedLength R D u := by
  have := large.width_le
  have : c * seedLength R D u ≤ 2 ^ u := calc
    _ ≤ seedLength R D u ^ 4 := Nat.mul_le_mul_right _ (constant.trans (Nat.pow_le_pow_left (by omega) 3))
    _ ≤ repeats R D u 0 ^ 4 := Nat.pow_le_pow_left (seedLength_le_repeats 0) 4
    _ ≤ _ := repeats_pow_le 0 (by have := gap_ge (R := R) (D := D); omega)
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast seedLength_pos R D u), one_mul]
  exact_mod_cast this

/-- So are O(N) events of probability 2^(-k), if k ≥ 3u. -/
theorem Large.negligible (constant : c ≤ D ^ 3) (rare : 3 * u ≤ k) : (c * 4 ^ u / 2 ^ k : ℝ) ≤ 1 / seedLength R D u := by
  refine le_trans ?_ (large.div_field_le constant)
  have : 4 ^ u * 2 ^ u ≤ 2 ^ k := le_trans (by rw [← mul_pow, pow_mul]; exact le_rfl) (Nat.pow_le_pow_right two_pos rare)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact_mod_cast Nat.mul_le_mul_left c this

end ManyRounds
