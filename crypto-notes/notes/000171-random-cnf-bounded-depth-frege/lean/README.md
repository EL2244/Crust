# Random CNFs of logarithmic width are hard for bounded-depth Frege, in Lean

Both theorems of the paper are proved in full, in Lean 4.34.1 with Mathlib. Nothing is assumed: the theorem of Linial, Mansour and Nisan and the Chernoff bound come, with their proofs, from the shared library.

| Statement | What it says |
|-|-|
| `RandomCNFsAreHard` | Theorem 1.1 |
| `QuadraticallyManyClausesAreHard` | Its case on the front page: *n*² clauses of width ⌊log₂ *n*⌋ |
| `SparseCNFsAreHard` | Theorem 1.2, for distinct subformulas and for size |
| `HypothesesCanBeMet` | A test: some CNFs meet the hypotheses of Theorem 1.2 and do have refutations of constant depth |
| `OverlapIsNeeded` | A test: without (Overlap), there are refutations of constant depth and polynomial size |

## What to read

To trust the result, read [`Statements.lean`](RandomFrege/Statements.lean) and [`Definitions.lean`](RandomFrege/Definitions.lean), which are under 90 lines together. Beyond Mathlib, they use the short files `CNF`, `Derivation`, `Frege`, `FregeDepth` and `RandomCNF` of `Shared/ProofSystems`, and the two definitions of `vars` in its `Expansion`. The tests also use `FregeComplete`.

Depth is stated as the number of alternations. `Printed.depth_translate` proves that this equals the depth of Section 8.1.

More tests are in [`Tests.lean`](RandomFrege/Tests.lean) and [`Tests/`](RandomFrege/Tests). In a complete system, the random formulas of Theorem 1.1 almost certainly have refutations of constant depth (`random_CNFs_have_refutations`), and Theorem 1.2 fails at every large constant width, with one *q* for all of them, since a fixed CNF has a refutation of fixed size (`width_is_needed`). Theorem 1.1 also holds for proofs of the tautology ¬*C*₁ ∨ ⋯ ∨ ¬*C*<sub>*m*</sub> in place of refutations (`negations_have_no_short_proofs`). The liar of Proposition 8.2 has to lie, since the tree of Figure 1 catches the true values of the gates (`honest_values_are_caught`).

To see why the result is true, start at `Main.lean`. It plays `short_refutation_catches` (`Reduction.lean`) against `exists_liar` (`Liar.lean`). The idea of the paper, that each gate makes its own repairs, is in `Labeling/Gate.lean`.

## The proof

| In the paper | In Lean | File |
|-|-|-|
| Section 8.2 | `sparse_likely` | `RandomFormulas` |
| Proposition 8.2 | `exists_liar` | `Search`, `Liar` |
| Section 8.4 | `short_refutation_catches` | `Reduction` |
| Section 9.1, resampling leaves no trace | `uniformPoint`, `Pr_pop` | `Stacks/Uniform` |
| Definition 9.1 | `Simple`, `SimpleFun`, `Small` | `Simple/`, `Sensitivity/Tail` |
| Lemma 9.2 | `Simple.boundary` | `Sensitivity/Fourier`, `Sensitivity/Boundary` |
| Corollary 9.3, Lemma 9.4 | `Simple.near`, `Rare.near`, `SimpleFun.few_moves`, `Small.nearby` | `Simple/Events`, `Sensitivity/Tail` |
| Lemma 10.1 | `reach` | `Stacks/Moves` |
| Lemmas 10.3 to 10.6 | `limit_exists`, `SettlesOn.stages`, `selector_limit`, `evades_or_predicts`, `evades_after` | `Limits` |
| Lemma 10.7, equation (9.2) | `SimpleFun.small`, `small_selectorList`, `small_firstPredicted`, `Pr_not_evades_le` | `Sensitivity/Lists` |
| Equations (11.1), (11.2) | `TameInputs.long_nearby`, `TameInputs.shortList` | `Labeling/ShortLists` |
| Lemma 11.4 | `OrCircuit.exceptional_rare` | `Labeling/Chains`, `Labeling/Circuit` |
| Proposition 11.5 | `OrCircuit.invariant` | `Labeling/Circuit` |
| Lemmas 11.6 to 11.8 | `firstTrue_noticesNothing`, `NoticesNothing.honest`, `repaired_eq_honest`, `exists_stable`, `repaired_noticesNothing` | `Labeling/Gate` |
| Section 11.4 | `guess_misses`, `search_fails`, `liar_gets_away` | `Liar` |

Two further files prove claims that the exposition makes and the theorems do not need. The front page tells the proof in terms of three probabilities: that of naming an unnoticed clause, that of noticing, and that of making a repair. `Chances.lean` has all three. `Remarks.lean` proves that with probability 1 − o(1) a random formula with at least 2<sup>*k*</sup>*n* clauses has a violated clause under every restriction leaving at most *n*/(50*k*) variables free. It also gives a bound on how many clauses (Degree) allows.

## Where the proof differs from the printed one

None of this affects the two theorems.

- Sizes are measured by the width *k* rather than by log *n*, so the bound *k* ≤ (*q* + 1) log *n* is not needed. For this reason, the bound in Lemma 11.4 is polylog/2<sup>*k*</sup> instead of polylog/*n*.
- "Simple" and "small" are properties of families of CNFs and functions, which makes the uniformity of their constants exact. A simple function may take quasipolynomially many values, which shortens Lemma 9.4. "Polylogarithmic outside a negligible event" is `Few`: for every inverse quasipolynomial there is a polylogarithm that is exceeded with at most that probability, up to a polylogarithmic factor.
- In Lemma 9.2 every move is reduced to a push, and one Fourier estimate covers them all. Only pops count toward the sensitive variables.
- In Definition 10.2 the spared variables need not belong to the clauses that are resampled.
- Lemma 10.7 is proved for the selectors that the proof uses, those that pick the first set with a simple property.
- Formulas are not rewritten with ¬ and ∨ but carry a sign, and all trees have the same height.
- The search is followed round by round, as in Section 6.

Example 11.2 and the other informal estimates of the front page and Part I are not formalized.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py random-cnf-bounded-depth-frege` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
