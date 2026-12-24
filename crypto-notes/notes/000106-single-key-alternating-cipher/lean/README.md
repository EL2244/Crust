# One key suffices, in Lean

This project proves the paper's three main theorems, with the printed constants, and what its abstract concludes from them. It also proves the known bound and attacks with which the paper compares them. Nothing is assumed beyond Lean's three standard axioms. Here is Theorem 1.1:

```lean
def OneKeySuffices : Prop :=
  ∀ (n r qe qp : ℕ) (δ : ℝ) (keys : Law (Fin (r + 1) → Block n)), 1 ≤ n → 1 ≤ r → 1 ≤ qe → 1 ≤ qp →
    (∀ i a, (keys.pr fun k => k i = a) ≤ δ) →
    Adv keys keyAlternating qe qp ≤ (256 * r * n) ^ (3 * r) * δ * qp * qe ^ (1 / r : ℝ)
```

The project uses Lean 4.34.1 and Mathlib.

## What to read

[Definitions](OneKey/Definitions.lean) and [Statements](OneKey/Statements.lean) say what is proved, in about 260 lines. They rest on Mathlib and on two files of the shared library: `Probability/Definitions` (finite distributions) and `Cryptography/Definitions/Queries` (algorithms with an oracle). Nothing else has to be trusted. [Sanity](OneKey/Sanity.lean) tests the definitions, and shows that weak ciphers fail them.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1, and the repeated key | `OneKeySuffices`, `RepeatedKeyIsSecure` | `Advantage/Main` |
| Theorem 1.2 | `ExplicitBound` | `ThreeRounds/ExplicitBound` |
| Table 1, three rounds with one key | `RealBlockSizes` | `ThreeRounds/Table` |
| Theorem 1.3 | `OnePermutationSuffices` | `OnePermutation/Theorem` |
| The rotated key | `RotatedKeyIsSecure` | `Rotation` |
| Abstract: one key takes just as many queries | `JustAsManyQueries` | `JustAsMany`, with its converse `no_more_queries` |
| Abstract and (4.1): the chains are concentrated on few keys | `MainEstimate`, `FewKeysHaveAChain`, `FewKeysHaveAChainOn128Bits` | `FullChains` |
| Theorem 8.5, sum capture | `SumCaptureTheorem` | `SumCapture` |
| The bound (1.2), and its row of Table 1 | `IndependentKeysAreSecure`, `RealBlockSizesForIndependentKeys` | `Known/IndependentKeys` |
| The generic attack | `TradeOffIsOptimal`, `ExponentIsOptimal` | `Known/GenericAttack` |
| Trying keys, and the slide attack | `TryingKeysWorks`, `IdenticalRoundsFall` | `Known/TryingKeys`, `Known/Slide` |
| Section 2.2: more chains than keys | `MoreChainsThanKeys` | `Known/ManyChains` |

The theorem that proves `OneKeySuffices` is `one_key_suffices`, and so on.

## Following the proofs

[Main](OneKey/Main.lean) is a guide to the files. The main idea, that a small sample of the queries would compress the answers, is in `Counting/Sample`, `Counting/Compression` and `Events/Prediction`.

| Paper | Lean |
|:-|:-|
| Lemmas 7.2, 7.9 and 7.11 | `Adv_le_of_deficit`, `deficit_le_chains`, `path_lemma` |
| Definition 8.1 and Corollary 8.8 | `ChainSystem.Typical`, `pr_not_typical` |
| Lemmas 8.2 and 8.4, Theorem 8.5, Lemma 8.7 | `pr_many_coincidences`, `Increments.azuma`, `sum_capture`, `pr_not_prediction` |
| Proposition 9.1, its two cases, and (4.1) | `Typical.card_rich_le`, `Family.half_uncrowded`, `Family.le_predictions`, `few_keys_have_many_chains` |
| Theorem 10.1 to Theorem 10.5 | `Adv_uniformKey_le`, `AlmostUniform.Adv_le_of_lists`, `AlmostUniform.Adv_le_of_dominates`, `Adv_le_codebook`, `AlmostUniform.Adv_le` |
| Lemmas 11.3 to 11.5 | `few_triples`, `Middle.few_crowded`, `Middle.few_spread` |
| Theorem 12.1, Lemmas 12.2 and 12.4, Proposition 12.5 | `uniform_key`, `pr_many_joining`, `RareSums.ex_card_bad_le`, `Good.deficit_le` |
| Lemmas 12.6, 12.8, 12.10 and 12.11 | `exists_state`, `State.le_weight_of_mem_starts` with `State.le_weight_of_query`, `State.Completion.next`, `State.le_success` |

## Differences from the paper

- Distinguishers are deterministic. `randomized_le_Adv` shows that this is no loss of generality.
- The abstract's claim about chains has no printed constant, so `FewKeysHaveAChain` borrows that of Theorem 1.1. It is stated for the chains of Figure 1, with any number of rounds. With that constant, three rounds need blocks of over 1600 bits before it reaches the range where chains outnumber keys. `FewKeysHaveAChainOn128Bits` reaches that range on 128 bits, for the example of Sections 2 and 3: after 2<sup>89</sup> queries of each kind, at most 2<sup>120</sup> keys have a chain on average.
- `MainEstimate` states (4.1) in expectation, with 2*M* exceptional keys, for chains that start at the cipher. `few_keys_have_many_chains` lets them start anywhere on the cycle, with keyed permutations as links.
- The intermediate results, including Theorem 10.1, have their own constants and failure probabilities. Lemma 8.4 is proved for martingales along the queries of a distinguisher, and Proposition 9.1 for end sets of known entries. Lemma 8.7 and Corollary 8.8 are proved with every set and entry in Definition 8.1 taken among the known entries, which is all that is used. Lemma 12.2 covers both ciphers, so Lemma 8.3 is not needed. Corollary 8.8 then gives Codegree for all but 8(*rn*)<sup>3</sup>*q* keys, with *q* a bound on the queries to each permutation.
- A weighted union bound (`compression`) replaces the relative entropy of Lemmas 11.1 and 11.2.
- In Section 12, integer heights on the vertices replace the aligned segments of paths, and one potential (`State.one_sub_risk_le`) replaces the moments of Lemma 12.12.

The row of Table 1 for two rounds, a theorem of Chen et al., is not formalized; the same holds for the other earlier work cited in the paper and for the informal estimates of Sections 2 and 3.

To check these proofs, run `python3 check.py single-key-alternating-cipher` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
