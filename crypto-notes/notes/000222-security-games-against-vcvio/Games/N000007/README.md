# Note 000007

The standard EUF-CMA game for Algorithms 6 to 8 of ML-DSA is a case of the note's textbook game; the classical bound of the note holds for every adversary of VCVio with bounded queries and messages (`bound_ofVCVio`). The [overview](../../README.md) explains the layer, programs with dice and what it means for a game to contain another.

Most links have two steps with one term between them: the note's game is tied to the term, and the term to the standard game. For forgery the terms are `value`, the chance of a forgery under the random oracle, and `valueP`, the same chance with the sponge over a uniform permutation as hash. For quantum adversaries they are `weight` and `Plain`, for quantum solvers `alone` and `beside`, and for other games and problems the forms `play`, `search` and `target`. `bound_ofVCVio` joins the two steps for the classical bound. `SecureQ` and `SecureC` are the forms of the note's quantum bound for rational and for complex amplitudes, and `SecureP` that of its bound over a random permutation.

| Game of the note | Standard game | The note's game and the term | The term and the standard game |
|---|---|---|---|
| `Textbook.succ` | EUF-CMA and SUF-CMA | `textbook_eq`, `value_le` | `value_eq`, `value_ofVCVio`, `strong_ofVCVio`, `atMost_iff` |
| `advMLWE` | noisy learning | | `mlwe_eq`, `mlwe_toVCVio` (up to the sign) |
| `succSTM`, `Target.succ` | SelfTargetMSIS | `oneOracle_eq` | `stm_toVCVio`, `target_toVCVio` |
| `succMSIS` | short integer solutions | `msis_eq` | `search_toVCVio` |
| `Processor.wins` | none | `wins_eq`, `calls_total` | `play_ofDice` |
| the same with the signer that shows rejected attempts | contains EUF-CMA and SUF-CMA | `leaky_contains`, `leaky_total` | `value_eq`, `leaky_standard`, `play_ofDice`, `weight_eq` |
| `Sponge.wins`, the left side of `SecureP` | a game over Mathlib's uniform permutation; on the binaries it contains EUF-CMA and SUF-CMA with the sponge as hash | `perm_total`, `valueP_le`, `onCalls_budget` | `perms_eq`, `wins_perm`, `valueP_eq`, `perm_standard` |
| `Amplitudes.oddsC`, the left side of `SecureC` | the quantum model of note 000005 | `oddsC_eq`, `lift_passes`, `plain_iff`, `calls_total` (on the calls of `Claim.playable`) | `weight_eq`, `algorithm_budget`, `algorithm_plain`, `xof_passes` |
| `QP.den` | the quantum model of note 000005 | | `den_le`, `circuit_cost` |
| the right side of `SecureQ` | the three problems, for quantum programs of note 000005 | `qred_eq`, `msis_eq`, `oneOracle_eq` | `mlwe_alone`, `stm_beside`, `msis_alone`, `target_quantum` |
| the right side of `SecureC` | the same, up to any ε | `rounded_near`, `oneOracle_near` | as above |

Completeness and the simulator of the sponge are not treated.

## Differences

**The scheme.** The note's adversary chooses rnd. A standard adversary draws it from any law, which gives hedged and deterministic signing. The algorithms sign the formatted message M′ without a context prefix; ML-DSA-87 refuses the empty M′. Loops are bounded: on reaching a bound the scheme returns an empty key or signature, or refuses. Signed messages have at most 2^31 bytes.

**The lattice problems.** They are VCVio's generic forms, each side using the note's ring, laws and tests of validity. On the right sides of the bounds, advantages against MLWE are equal, and a solver of a search problem does at least as well in the standard game. `succSTM` gives the solver the table of SampleInBall and has the game query the oracle for the last value. VCVio looks the value up in the solver's table, which adds one query to the solver's count.

**Quantum programs.** `weight_eq` maps the quantum programs of note 000005 that roll dice and call the oracle in one fixed way to adversaries of `SecureC`. `den_le` runs in reverse, from algorithms with rational amplitudes, and hence applies to solvers rather than forgers. A solver with real amplitudes is compared through its rounded form, which keeps its budgets in `rounded_near`. In `stm_beside` the solver answers the points outside H from its own random oracle, which it also calls in superposition.
