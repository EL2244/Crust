# Six Luby–Rackoff rounds, in Lean

Every theorem of the paper is proved here with its printed constants, over any two finite groups. The main one is that q ≤ N/24 adaptive encryptions and decryptions tell six Feistel rounds from a uniform permutation with advantage at most 100 q²/N². The project uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms.

## What to read

[Definitions](LubyRackoffSix/Definitions.lean) and [Statements](LubyRackoffSix/Statements.lean) run to roughly 100 and 120 lines. Besides Mathlib, they use three short files of the shared library: finite probability (`Probability/Definitions`), distinguishers and ideal permutations (`Cryptography/Definitions/Queries`), and the usual Feistel network (`Cryptography/Definitions/Feistel`). `SixRoundsAbelian`, which covers XOR and modular addition, uses the shared definitions alone. [Main](LubyRackoffSix/Main.lean) pairs each statement with its proof.

| Paper | Statement | Proof |
|-|-|-|
| Theorem 1.1 | `SixRounds`, `SixRoundsMultiUser`, `SixRoundsAbelian` | `Distinguishers/SixRounds`, `Abelian` |
| Theorem 5.2, every transcript | `EveryTranscriptSix`, `EveryTranscriptSeven` | `Outer/EveryTranscript` |
| Theorem 5.3, five and four rounds | `FiveRounds`, `FourRounds` | `Fewer/FiveAndFour` |
| Corollary 5.4, 6k rounds | `MultiplesOfSixRounds` | `Distinguishers/Cascade` |
| Section 3, the bound 8q/N is true | `EarlierBound` | `Abelian` |
| Section 4, 4N queries break six rounds | `QueriesAreOptimal` | `Limits/KeySearch` |
| Section 4, the five-round bound is tight | `FiveRoundsAreTight` | `Limits/CountingPairs` |
| Proposition A.1, the gap | `ImpossiblePatterns` | `Limits/ImpossiblePatterns` |

`Sanity`, `Abelian` and [ByCounting](LubyRackoffSix/ByCounting.lean) test the definitions. The first checks that weak ciphers lose the games: one round, users who share a key, and four rounds, which miss the bound of Theorem 1.1 after two queries. The second shows that the networks here agree with those in the shared library. The last one obtains Theorem 1.1 for a single user by directly counting keys and permutations, and its statement uses nothing but Mathlib and half a page of its own. `six_rounds_two_queries` shows that the bound of Theorem 1.1 has the right order for q = 2: with both halves in one group of order N ≥ 8, the advantage is at least 1/(2N²). `impossible_patterns_example` and `impossible_patterns_larger_example` check the instances of Proposition A.1 with n = 64 and q = 2⁴⁸ or 2⁵¹.

## The proof

The heart is Proposition 6.2, `four_middle_rounds`. Start at [Middle/FourRounds](LubyRackoffSix/Middle/FourRounds.lean), which states it and puts it together in one page. Its quantities S, W, C and Π are defined in [Middle/Quantities](LubyRackoffSix/Middle/Quantities.lean), with `Distinct` from `Rounds` and the indicator `𝟙[P]` from `Indicators`.

| Step | Paper | Lean, in `Middle/` |
|-|-|-|
| Each collision cancels against an equation | Section 6.1 | `one_sub_middleRatio_le` in `Patterns` |
| Swapping bins makes an equation true and keeps the pattern | Lemma 6.4 | `Swapping`; `one_more_equation` in `Imposing` |
| Every failure has a witness | Lemma 6.7 | `Witnesses`, `Trees`; `switchable` in `Search` |
| The steps of a witness are independent | Lemma 6.9 | `Occurring` |
| The witnesses have little weight | Section 6.4 | `CountingChains`, `SameValue`, `CountingWitnesses`, `TotalWeight` |

Lemmas 7.1 and 7.2 are in `Outer/FirstRound`. Lemma 5.1 is `expectation_method` in the shared library. The remarks after Theorem 5.2 are `transcriptProb_six_ge_worst_case` and `ex_chanceAgreements_le`, which bounds the mean of T₁* + T₆* ≥ T.

## Where Lean and the paper differ

- The paper finds a witness and then shortens it until its steps are independent. Here the search stops at the first pair of related queries, and a cycle of ties is just another witness. Lemmas 6.7 and 6.9 are stated for these witnesses, which occur only if their steps are independent. The six cases then have different constants, and their sum still gives Proposition 6.2 as printed.
- Lemma 7.1 appears as its bound on factorial moments, and only for the size of a class, which is where it is used. Lean proves the part of the last sentence of Lemma 7.2(a) stating that the quotient of the two words is uniform.
- In three places an intermediate estimate is a little weaker than in the paper, but the constants of the theorems still follow. The first half of (7.1) uses the mean of the squared norms instead of the product of the norms, and Steps 1 and 4 of the proof of Theorem 5.3 use 3/2 and 3.3 rather than 1 and 3.22.
- Proposition A.1 is proved by drawing the pairs one at a time, without Stirling numbers.
- Where Section 4 says that the key search "almost always" succeeds, Lean states the advantage 1 − 4⁻ᴺ that the printed count gives, with both halves in any abelian group of order N ≥ 8.

## Not formalized

- **The heuristic attack on five rounds with decryption, and the estimate for counting pairs in six rounds with q > 2.** The paper does not claim these as theorems.
- **What Proposition A.1 implies about two earlier texts.** The proposition is proved, and the rest is a matter of reading them. The Lean files include some of the numerical remarks in Appendix A: the figures 0.89 and e⁻⁵¹¹, the bound 8q/N on the advantage against six rounds, and the loss 8q/N for every transcript in the two cases that the paper settles (`earlier_transcript_bound`). The comparisons for four, five and 6k rounds are not included.

To check these proofs, run `python3 check.py six-round-luby-rackoff-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
