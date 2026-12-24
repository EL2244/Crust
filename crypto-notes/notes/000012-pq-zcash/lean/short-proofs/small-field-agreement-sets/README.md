# Lean proofs for short agreement sets

This folder proves the main results of [Decoding short agreement sets in a small-field polynomial test](../../../notes/short-proofs/small-field-agreement-sets.md). A polynomial over a small field $B$ checks a claim over its cubic extension $F$. If the claim's weights come from random folds, first of the rows and then of the columns, the protocol is round-by-round knowledge sound with the threshold of Theorem 1.

The proofs build on [those for the polynomial-multiplier test](../reed-solomon-polynomial-multipliers). The sources write `As` for $A$, `j` for $\iota$, *table* for an array, *coin* for a challenge, and *label* for a round's error.

## Lemmas

| On the page | In Lean | Scope |
|-|-|-|
| Lemma 1 | `patterns`, `patterns_total` | The bound by a dimension, and by a binomial coefficient |
| (G1) to (G3) | `generic_point`, `exists_place` | Substitutes, both proved. Given 28 points that differ in every coordinate, some prime ideal holds every cubic through them and makes no coordinate constant. Over an algebraically closed field, a nonconstant function takes each value at some place |
| Lemma 2 | `cubic` | `cubic28` restates it for 28 points with no geometric hypothesis, and `cubicB` does so over $B$ |
| Lemma 3 | `fraction`, `fraction3` | The pair $(d_1,d_1)$, with abstract nodes in place of conjugates; and the pair $(2,27)$ |
| Lemma 4 | `one_table` | In full |
| Lemma 5 | `masks` | The linear map is onto the triples that meet the $t$ relations. Uniformity is not stated |

## Theorems

Theorem 1 and Corollary 1 are proved for $c=3$ and $d_0=2$, when the second polynomial tests every row and the inner protocol does not read $z$. They take the errors of the round of $z$ as hypotheses, which Theorem 1G of the multiplier test, Lemma 4 and Theorem 2 supply.

| On the page | In Lean | Scope |
|-|-|-|
| Theorem 1 | `compiled_knowledge_sound_prod`, `compiled_knowledge_sound_dual` | The two forms. The dual form allows deleted points and a nonzero scalar |
| Its round of $\zeta$ | `zeta_round`, `zeta3` | For the two pairs of Lemma 3 |
| Its column rounds | `col_product`, `col_dual` | For the two forms |
| Extraction from part of the domain | `subsets` | For either form, under the conditions of Theorem 1, if also $\Theta+1\ge k+2r$ and $2\mu\le r$. `subsets_small`, in [`SubsetsInstance.lean`](SubsetsInstance.lean), is an instance in the product form at the sizes of shape 2 |
| Corollary 1 | `one_table_soundness` | With $(A-1)^3$ bad values per degree in a row round. The extractor is the unique array with enough matches, not the page's decoder |
| Theorem 2 | `trace_seed_round`, `trace_seed_round_quad`, `trace_seed_round_cubic` | A common denominator, without the uniqueness of the fractions |

## The two implemented shapes

`builtSmall` and `builtLarge` apply Theorem 1 to shapes 2 and 3, at the numbers of option 2, with power seeds and a field $B$ of $2^{64}$ elements. `familyLast_sharp` carries the theorem to a hand-written model of the last level of [the cell prototype's prover](../../../code/shared/cell-prototype), and `sharp_noninteractive` makes that non-interactive, with several Merkle roots, for any hash format that meets the grinding bound and any final check that reads only the opened columns. `sharp_argument` proves both conditions for the final sumchecks and the format of [`GrindingFormat.lean`](../reed-solomon-polynomial-multipliers/PolyMultipliers/GrindingFormat.lean), when the claim reads the earlier trees only at opened positions.

`folds_small_shape` and `folds_large_shape` take the inner protocol to be any prefix followed by the row folds and the column folds, and so prove Hypothesis (P) for the model. They give these errors, before grinding.

| Round | Shape 2 | Shape 3 |
|-|-|-|
| Seeds | $2^{-137}$ | $2^{-137}$ |
| Added to a column round | $2^{-140}$ | $2^{-141}$ |
| $\zeta$ | $2^{-148}$ | $2^{-141}$ |
| Points | $2^{-118}$ | $2^{-122}$ |

They assume that the scheme is knowledge sound when it sends the array in the clear. They also assume that later rounds soundly prove the merged equation, for all views whose messages meet their degree bounds. `closed_small` and `closed_large` treat a linear claim, with the final sumchecks as the later rounds, and need only the first assumption.

`rowTrace_small` and `rowTrace_large` give option 6, with trace seeds and the product form. They assume that the inner protocol is sound for fixed arrays, and draws its weights by row folds and then column folds. Their errors at the points are $2^{-120}$ and $2^{-125}$.

## Instances and broken variants

In [`LevelInstance.lean`](LevelInstance.lean), `witness_small` satisfies every hypothesis of `folds_small_shape` for a relation in which a given array is the only witness, and `level_complete` proves that the scheme accepts an honest prover if the earlier and later rounds are complete, a zero offset is allowed and no column challenge can equal 1. For challenges drawn from all of $F$, the multiplier test's `familyLast_complete` shows that the level accepts on every run in which none does. The file [`IndependentWeights.lean`](IndependentWeights.lean) contains `s1` and `folds`, which satisfy the hypotheses of `rowTrace_small` and `rowTrace_large` on the inner protocol. `needs_indep` and `needs_indep_over_F` refute the product form of Theorem 1 when the row weights are dependent over $B$, or the column weights over $F$.

Extractors and decoders are defined by choice, so their running time is not modeled.
