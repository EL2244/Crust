import Vrf.Hash.Secrecy.Guess
import Vrf.Hash.Secrecy.Witness.Met
/-! # The premises on guesses hold together -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
/-- Hashes, asks for one output of owner 0, and guesses an output of owner 1. -/
def guesser : trees.Player (List (trees.Entry × trees.Out)) := fun _ => .ask (.inl []) fun a =>
  .ask (.inr (.output (0, (0, ⟨0, by decide⟩), []))) fun _ => .ret [((1, (0, ⟨0, by decide⟩), []), a)]
/-- For 2^40 chain trees of 2^20 slots at the byte map, a guesser with one hash and one request meets the premises with δ = 2^-196. -/
theorem guessing : ((2 ^ 40 : ℕ) * 2 ^ 10 * (1024 : ℕ) / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 196 ∧ (∀ i, Law.Calls Sum.isLeft (guesser i) 1) ∧
    Plays Sum.isLeft 0 0 1 guesser :=
  have c i : Law.Calls Sum.isLeft (guesser i) 1 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  ⟨atPage.1, c, (playsAll ..).1 _ 1 c⟩
end Vrf.Hash.Secrecy.Witness
