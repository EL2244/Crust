import RandomShortening.Theorem
import RandomShortening.LPN.LowNoise
import RandomShortening.Remarks.BCH.Balanced
import RandomShortening.Remarks.CrowdedMaps
import RandomShortening.Remarks.FarFromRandom
import RandomShortening.Remarks.LastTerm
import RandomShortening.Remarks.ReedSolomon

/-!
# Every statement, with its proof

To follow the proof of the theorem, start with `NextRow.lean`, where its two halves meet, and go on to `Growth.lean`.
-/

namespace RandomShortening

-- The theorem
example : BalancedCodesBecomeRandom := balancedCodesBecomeRandom
example : SmallerDimensionSuffices := smallerDimensionSuffices
example : DownToAnyDimension := downToAnyDimension
example : AnyField := anyField
example : CodesOverAnyField := codesOverAnyField
example : RandomKeptRows := randomKeptRows

-- LPN is decoding with hints
example : RandomnessWithoutNoise := randomnessWithoutNoise
example : HintsFromLPN := hintsFromLPN
example : LPNFromHints := lpnFromHints
example : QuasiPolynomialEquivalence := quasiPolynomialEquivalence
example : LowNoiseIsEasy := lowNoiseIsEasy

-- The examples, the limits of the theorem, and the idea of its proof
example : MostCodesAreBalanced := mostCodesAreBalanced
example : DualBCHIsBalanced := dualBCHIsBalanced
example : TwoOnesForever := twoOnesForever
example : TwoOnesNeverRandom := twoOnesNeverRandom
example : CountingBound := countingBound
example : NearlyQuadraticIsNeeded := nearlyQuadraticIsNeeded
example : ReedSolomonForever := reedSolomonForever
example : ReedSolomonNeverRandom := reedSolomonNeverRandom
example : LastTermIsNeeded := lastTermIsNeeded
example : CrowdedMaps := crowdedMaps

end RandomShortening
