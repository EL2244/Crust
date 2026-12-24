import LogDepthKeys.Protocol.Reduction
import LogDepthKeys.Classes.Security
import LogDepthKeys.Puzzle.OneWay
import LogDepthKeys.Companion.Steps
import RandomizedEncodings.FewSteps

/-!
# The main theorems

The companion note 000121 gives a short chain of decoders for every function that is slightly too deep. One party alone makes a
puzzle of it. Two parties make that puzzle together, which is the reduction of Theorem 6.1. For a universal function,
this is Theorem 1.1.
-/

noncomputable section

namespace LogDepthKeys

/-- **Theorem 7.7**, from the project of the companion note. -/
theorem short_chains : ShortChains := shortChains_of_fewSteps RandomizedEncodings.few_steps

/-- **Section 2.4.** -/
theorem puzzle_reduction : PuzzleReduction := puzzleReduction_of_chains short_chains

/-- **Remark 9.4.** -/
theorem puzzle : Puzzle := puzzle_reduction.puzzle

/-- **Theorem 6.1.** -/
theorem reduction : Reduction := reduction_of_chains short_chains

/-- **Theorem 1.1.** -/
theorem key_agreement : KeyAgreement := reduction.keyAgreement

/-- **Theorem 6.2 and Section 5.** -/
theorem other_assumptions : OtherAssumptions := reduction.otherAssumptions

end LogDepthKeys
