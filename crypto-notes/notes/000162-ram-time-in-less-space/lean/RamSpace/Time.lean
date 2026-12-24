import RamSpace.Languages
import Shared.Complexity.Machines.Halting

/-! # The running time of the simulation

A machine that halts repeats no configuration. Since `n ≤ 2 ^ w`, the position of its input head costs no more than a word. -/

namespace RamSpace

open Complexity

theorem exponential_time : ExponentialTime := by
  intro R K t constructible decides
  obtain ⟨T, c, run⟩ := simulation R K t constructible decides
  obtain ⟨k, time⟩ := T.exists_time_of_space
  refine ⟨T, 2 * c + (2 + k * (2 * c + 1)), fun x => ?_⟩
  obtain ⟨⟨_, outputs⟩, space⟩ := run x
  have word := le_spaceBound (decides x).pos (R.two_le x.length)
  dsimp only at space
  generalize spaceBound (t x.length) (R.w x.length) = S at word space ⊢
  have pos : 0 < S := Nat.zero_lt_of_lt ((R.two_le _).trans word)
  have constant : c ≤ c * S := Nat.le_mul_of_pos_right c pos
  have positions : x.length + 2 ≤ 2 ^ (2 * S) := calc
    x.length + 2 ≤ 2 ^ S + 2 ^ S :=
      Nat.add_le_add ((R.le_two_pow _).trans (Nat.pow_le_pow_right two_pos word)) (Nat.pow_le_pow_right two_pos pos)
    _ = 2 ^ (S + 1) := by ring
    _ ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨space.mono (by rw [add_mul, mul_assoc]; omega), (time _ _ _ _ outputs space).mono ?_⟩
  calc (x.length + 2) * 2 ^ (k * (c * S + c + 1))
    _ ≤ 2 ^ (2 * S) * 2 ^ (k * (c * S + c * S + S)) :=
      Nat.mul_le_mul positions (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k (by omega)))
    _ = 2 ^ ((2 + k * (2 * c + 1)) * S) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right S (Nat.le_add_left ..))

end RamSpace
