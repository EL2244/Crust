# Note 000005

The note's [references](../../../000005-pq-voprf/references/) prove its programs isomorphic to VCVio's and treat query bounds, the random oracle and the two assumptions, PRF and MLWE, for programs with uniform coins; the two files linked below cover arbitrary coins.

| In the note | Counterpart | Relation |
|---|---|---|
| `Close`, `adv` | `etvDist` | equal ([N000005.lean](../VCVio/N000005.lean)) |
| `Cost`, `Det` | `IsRollBound` of PolyFun, to which VCVio's query bound unfolds | equal for all programs |
| `evalLog` | `simulateQ` with a cache | equal |
| `ro D` | `withCaching` | equal for all programs and all laws `D` |
| `prfAdv`, `mlweAdv` | `prfRealExp`, `prfIdealExp`, `NoisyLearning` | at most VCVio's advantage for some value of the coins, taken as advice ([N000005Games.lean](../VCVio/N000005Games.lean)) |
| games for oblivious PRFs and tokens, quantum adversaries | none | |

VCVio's adversaries have fair dice only. For some value of its coins, taken as advice, an adversary of the note against one of the two assumptions is one of VCVio's with at least the same advantage. The ideal function takes values in the roots of unity; distinguishers for MLWE draw their coins first.
