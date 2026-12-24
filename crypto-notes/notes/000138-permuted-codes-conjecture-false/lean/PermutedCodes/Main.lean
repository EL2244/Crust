import PermutedCodes.Algorithm.Size
import PermutedCodes.Binary.Counterexample
import PermutedCodes.Puzzles
import PermutedCodes.ReedSolomon
import PermutedCodes.Sanity

/-!
# The general permuted codes conjecture is false

This file imports all the proofs, and puts the three refutations together.
-/

namespace PermutedCodes

theorem conjecture_is_false : ConjectureIsFalse := by
  refine ⟨fun K _ _ _ card => ?overF64, ?overF2, conjecture_fails_at_every_rate⟩
  case overF64 =>
    obtain ⟨C, explicit, fast, -, parameters, recognizes⟩ := counterexample K card
    exact not_conjecture (k := 7) explicit fast (by norm_num) parameters (by simpa only [Nat.cast_ofNat] using recognizes)
  case overF2 =>
    obtain ⟨C, A, explicit, fast, -, parameters, η, pos, k, recognizes⟩ := binary_counterexample
    exact ⟨η, pos, not_conjecture explicit fast (by norm_num) parameters recognizes⟩

end PermutedCodes
