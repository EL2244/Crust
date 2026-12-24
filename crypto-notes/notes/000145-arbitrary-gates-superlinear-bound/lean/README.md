# The lower bounds in Lean

This project proves that sorting takes *n* (log *n*)<sup>*c*</sup> wires in circuits of any depth with arbitrary gates, and the paper's bounds for common bits and for disjunctions of CNFs. Nothing is assumed. The companion note's Theorem 7.8 on signed sums (our Theorem 8.3) is imported from its project, `p-needs-superlinear-circuits`, where it is proved as `no_cheap_data_movement`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

Theorem 1.1 reads

    ∃ c > 0, ∀ᶠ n in atTop, ∀ s : ℕ, HasWires (sortingMap n) s → n * logb 2 n ^ c ≤ s

## What to read

[Definitions](ArbitraryGates/Definitions.lean) and [Statements](ArbitraryGates/Statements.lean) say what is proved, in 230 lines. From the shared library they take circuits, decision trees and polynomial time (`Complexity/Definitions`), binary numbers (`Complexity/Bits/Binary`), CNFs (`ProofSystems/CNF`), and the definitions of probabilities and signs. Everything else, including the stable sort `Tuple.sort`, comes from Lean 4.34.1 and Mathlib.

| Paper | Statement | Theorem |
|:-|:-|:-|
| the front page: one block length is hard in all three models | `SomeBlockLengthIsHard` | `some_block_length_is_hard` |
| Theorem 1.1: arbitrary gates | `WireBound` | `wire_bound` |
| Corollary 1.2: sorting numbers | `NumberSortingBound` | `number_sorting_bound` |
| Section 2: small circuits are not lucky | `NoLuckyCircuits` | `no_lucky_circuits` |
| Theorem 5.1: common bits | `CommonBitsBound` | `common_bits_bound` |
| Theorem 5.2: disjunctions and thresholds of CNFs | `CNFBound` | `cnf_bound` |
| the abstract: one ε for every constant width | `OneExponentForAllWidths` | `one_exponent_for_all_widths` |
| Theorem 6.3: the correlation bound | `CorrelationBound` | `correlation_bound` |
| the functions are computable in polynomial time | `Explicit` | `explicit` |
| sorting networks compute them | `SortingNetworkBound`, `BlockSortingNetworkBound` | `sorting_network_bound`, `block_sorting_network_bound` |

[Sanity](ArbitraryGates/Sanity.lean) tests the definitions. Each model computes every function within the obvious bounds, circuits with arbitrary gates compose, and the functions do sort. The bounds are not automatic: parity is a disjunction of 2<sup>*n*/*k*</sup> *k*-CNFs, O(log² *W*) gates for each bit predict the sorting form perfectly on blocks of *W* words, one probe is enough when the keys are common bits, and a circuit with no gates sorts whenever all keys are zero. No map needs more than *n*² wires, and [most maps](ArbitraryGates/Sanity/MostMaps.lean) need more than *n*²/5.

## Following the proof

[Main](ArbitraryGates/Main.lean) joins the two halves of the argument. Every file opens with its idea.

| Step | Paper | Theorem | Start at |
|:-|:-|:-|:-|
| bet on the wide gates, on the common bits, or on a CNF | Section 7 | `HasWires.lucky`, `HasProbes.lucky`, `bet_on_cnf` | [Bets](ArbitraryGates/Bets.lean) |
| routing is expensive, yet luck at all levels would make it cheap | Theorem 8.3 with Lemma 9.5; Corollary 9.3 | `routing_is_expensive`, `all_levels` | [Recursion](ArbitraryGates/Recursion.lean) |
| a predictor of one bit guesses all the words | Section 5.2, Step 1 of Lemma 11.2 | `fourier_sampling` | [Level/Guesser](ArbitraryGates/Level/Guesser.lean) |
| guess the words, check the hashes, and even out the chances | Proposition 9.2, Section 11 | `one_level` | [Level](ArbitraryGates/Level.lean) |
| what the level below can move | Section 10 | `Router.equipment` | [Level/Equipment](ArbitraryGates/Level/Equipment.lean) |
| long words along an expander | Lemma 10.7 | `seven_hops` | [Moves/SevenHops](ArbitraryGates/Moves/SevenHops.lean) |
| near misses cancel | Lemma 8.5 | `few_exceptions` | [Sums/FewExceptions](ArbitraryGates/Sums/FewExceptions.lean) |
| the errors of the calls multiply | Lemma 8.7 | `Program.error_reduction` | [Sums/ErrorReduction](ArbitraryGates/Sums/ErrorReduction.lean) |

A search for any other lemma's number finds its counterpart. The sparsification lemma, the discriminator lemma and columnsort, which the paper cites, are proved here, and Batcher's network is proved in the shared library. Besides its Theorem 7.8, the companion's project supplies the selection of few items (its Lemma 9.2), general rules for signed sums and kernels, basic Fourier analysis, and a tactic that counts gates.

## Differences from the paper

- **Theorem 6.3 is a little stronger.** It keeps the paper's exponent ν/*L*¹⁵ and holds for any number of blocks, not just for powers of two.
- **The proofs have the paper's steps, with other bookkeeping and other constants.** So they verify the theorems, not each lemma as printed. One exponent *c* serves all three models, and it is smaller than those in Section 7.
- **Some steps are simpler.** No circuit does field arithmetic, because the seeds are short enough to be looked up in tables. A hash is a single bit, and a mismatch changes the sign of a run. Lemma 8.5 is needed only for numbers. Lemma 11.1 counts sorted lists instead of discarding repeated keys. Lemma 9.5 amplifies once at the end, so Lemma 8.7 does not need its parameter Λ. The files say where else they differ.

The informal estimates of Part I are not formalized, and neither is the background that the proofs do not use: the classical lower bounds, superconcentrators, and Valiant's consequence for series-parallel circuits.

To check these proofs, run `python3 check.py arbitrary-gates-superlinear-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
