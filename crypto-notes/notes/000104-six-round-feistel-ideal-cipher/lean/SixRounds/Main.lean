import SixRounds.Six.Main
import SixRounds.Six.Time
import SixRounds.Rounds.Adding
import SixRounds.Rounds.Minimum
import SixRounds.Birthday.Main

/-!
# The theorems

This file puts together the theorems on six rounds. The attack on five is in `Rounds.Five`, the birthday bounds are in
`Birthday.Main`, and rounds are added in `Rounds.Adding`.
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

/-- The simulator of `Six.Simulator`, with a table of `306 q²` entries, runs in polynomial time and convinces every
distinguisher. -/
theorem six_rounds_suffice : SixRoundsSuffice := by
  obtain ⟨σ, efficient, simulates⟩ := (Six.simulator_runsInPolyTime (M := fun p => 306 * p.q ^ 2) (by ptime)).exists_program
    (qS := fun p => 2 * (306 * p.q ^ 2) ^ 4) (by ptime)
  refine ⟨σ, efficient, fun p => (simulates p (Six.convinces p.q Six.isSolver_eliminate)).mono le_rfl ?_ (by simp)⟩
  rw [show 2 * (306 * p.q ^ 2) ^ 4 = 2 * 306 ^ 4 * p.q ^ 8 by ring]
  omega

theorem more_rounds_suffice : MoreRoundsSuffice := six_rounds_suffice.moreRounds

theorem six_is_the_minimum : SixIsTheMinimum := more_rounds_suffice.minimum

theorem blocks_of_256_bits : BlocksOf256Bits := by
  intro κ
  obtain ⟨six, -, h₆⟩ := six_rounds_suffice
  obtain ⟨ten, -, h₁₀⟩ := ten_rounds_efficiently
  exact ⟨⟨_, (h₆ { n := 128, κ, q := 2 ^ 11, r := 6, t := 0 }).mono le_rfl (by norm_num) (by norm_num)⟩,
    _, (h₁₀ { n := 128, κ, q := 2 ^ 55, r := 10, t := 8 } (by norm_num)).mono le_rfl (by norm_num)
      (by norm_num [tenRoundBound, Nat.factorial])⟩

end SixRounds
