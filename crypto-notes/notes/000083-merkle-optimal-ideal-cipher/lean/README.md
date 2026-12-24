# Merkle's puzzles are optimal for ideal ciphers too: the Lean proofs

If Alice and Bob ask at most *Q*<sub>A</sub> and *Q*<sub>B</sub> queries to an ideal cipher, then with 420 *Q*<sub>A</sub>*Q*<sub>B</sub>/γ
queries Eve finds Bob's secret as often as Alice does, less γ. This and the paper's other three theorems are proved here, with
their constants. Nothing is assumed, not even the theorem of Barak and Mahmoody, which is a consequence (`BarakMahmoody`). The
proofs go through the paper's eight lemmas.

## What to read

To trust the results, read [Definitions](MerkleOptimal/Definitions.lean) and [Statements](MerkleOptimal/Statements.lean), about
250 lines, and the 400 lines of the shared library that they use: `Shared.Probability.Definitions`, and `Queries`, `Protocols` and
`OracleProtocols` in `Shared.Cryptography.Definitions`. Everything else in the statements is Mathlib's. The shared library's `Law` is
equivalent to Mathlib's `PMF` with finite support (`Law.equivPMF`, in `Shared.Probability.PMF`).

To see why they are true, start with [Main](MerkleOptimal/Main.lean), which also gives an order for the other files. The paper's
idea is in [Oracles/Cipher](MerkleOptimal/Oracles/Cipher.lean): two entries of one key count as a fraction of a common query, and
the size of the table cancels. Eve is in [Sequential/Attack](MerkleOptimal/Sequential/Attack.lean).

| Paper | Statement |
|-|-|
| Theorem 1.1, ideal ciphers | `IdealCiphers`; for the shared library's cipher by itself, `UsualIdealCipher` |
| Theorem 4.1(a), random oracles | `RandomOracles`, `UsualRandomOracle`, `BarakMahmoody` |
| Theorem 4.1(b), and its move to a cipher in Section 10 | `LowerBound`, `LowerBoundForCiphers`; for every small loss, `TightForSmallLoss` |
| Theorem 5.1, few batches | `FewBatches`, `FewBatchesForCiphers`, `FewBatchesForAnyLoss` |
| Section 5, the remark that a hash chain needs *n* batches | `BatchesAreNeeded` |
| Theorem 6.1, forward queries only | `LargePermutations`, `OnePermutationPerLength` |
| The abstract and the end of Section 12, a single one-way permutation | `OneWayPermutation`; with a random oracle beside it, `OnePermutationOfAnySize` |
| (Two tests of the model) | `AlicesSecretToo`, `BatchesAreQueries` |

In `Main`, `Corollaries` and `Sanity`, the theorem `ideal_ciphers` proves `IdealCiphers`, and so on. The last file has more
tests. `cipher` and `forwardOnly` are products of one uniform permutation for each key (`cipher_eq_pi`, `forwardOnly_eq_pi`). An
ideal cipher, a family of large permutations with forward queries and a single one can each carry a protocol that takes order
*Q*<sub>A</sub>*Q*<sub>B</sub>/γ queries to break (`cipher_unbroken`, `forwardOnly_unbroken`, `oneWay_unbroken`). Coins do not help Eve
(`coins_do_not_help`), and every attack is also an attack in batches (`queries_are_batches`).

| Lemma | Theorem | File |
|-|-|-|
| 8.1, cut and paste | `cut_and_paste`, `mem_withViews_iff` | `Views/Executions`, `Views/Cells` |
| 8.2, comparison with the marginals | `comparison_with_marginals`, `near_product` | `Views/Idealized`, `Sequential/Moves` |
| 8.3, two-sided bound | `sandwich`, `two_sided_bound`, `first_failure_le`; `atLeastIndependent`, `overlapBoundsCorrelation` | `Views/Failure`; `Oracles/Cipher` |
| (Heavy query), (Time step), (Output) | `heavy_query`, `time_step`, `output` | `Views/Estimates` |
| 9.1, potential | `potential` | `Sequential/Potential` |
| 9.2, feasible sequences | `fixed_threshold`, `rising_threshold`, `short_for_large_loss`, `feasible_sequence` | `Sequential/FeasibleSequences` |
| 11.1, cost | `rarely_not_ok`, `sum_cost_le` | `Batches/Cost` |
| 11.2, gain | `le_sum_gain` | `Batches/Gain` |
| 12.1, planted collisions | `sum_Ω_le`, `Γ_le_Ω`, `planted_collisions` | `Forward/Planting`, `Forward/Domination`, `Forward/Oracle` |

## How it differs from the paper

- In the shared library's protocols Alice speaks first, and the parties have no memory but may repeat a query for free. Neither
  loses generality. All of Eve's queries count, on every branch of her decision tree, so the lower bounds are on her worst case.
- The random limit ζ is integrated out, so an execution with accumulated overlap *y* ≤ 1 is counted with weight (1 − *y*)². In
  Lemma 8.2, *bad* is defined as its union bound, and the last claim has β in place of *J*, as Section 9 uses it.
- Lemmas 8.3 and 9.1 are proved for two measures, one below the real probability and one above it, so that Section 12 can use them
  as they stand. The measure of Lemma 12.1 is built one step at a time. Eve reads the small permutations of Theorem 6.1 as part of
  cl, so there is no averaging over them.
- No constant changes, but a few auxiliary choices differ: the measure ω for a cipher, the weight *p* in Lemma 12.1, and the sequences of Lemma 9.2, which need not keep ε < 1/2.
- Four things are not formalized: the remark on Eve's average cost in Section 4, the informal protocol of pairs that opens
  Section 6, the appendix on the text of Barak and Mahmoody, and the results that the paper only cites, which no proof uses.

## Checking it

The project uses Lean 4.34.1 and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py merkle-optimal-ideal-cipher` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
