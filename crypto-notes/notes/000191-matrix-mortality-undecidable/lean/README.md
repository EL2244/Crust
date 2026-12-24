# Mortality of 2×2 integer matrices, in Lean

This project proves the three theorems of [the paper](../matrix-mortality-undecidable.pdf) as they are printed, using Lean 4.34.1 and Mathlib. Theorem 1.1 reads

```lean
def FixedSetMortality : Prop :=
  ∃ S : Set (Mat 2 ℤ), S.Finite ∧ (∀ A ∈ S, 0 < A.det) ∧
    ¬ComputablePredOn {R : Mat 2 ℤ | R.rank = 1} fun R => Mortal (S ∪ {R})
```

Nothing is assumed. Minsky's theorem (Theorem 4.2) is proved in the shared library, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What to read

[`Statements.lean`](MatrixMortality/Statements.lean) and [`Definitions.lean`](MatrixMortality/Definitions.lean) are each a page long. Mathlib supplies matrices, generated semigroups, the action of GL₂(ℚ) on the projective line, and computability. One short file of the shared library, [`Shared/Complexity/Definitions/Partrec.lean`](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Partrec.lean), specifies how a matrix is given to an algorithm and defines `ComputablePredOn`, meaning decidability under a promise about the input.

A problem could be undecidable merely because no algorithm can read its input. [`Sanity.lean`](MatrixMortality/Sanity.lean) rules this out: the entries of a matrix, the numerator and denominator of a fraction, and the sign and size of an integer are computable from the input (`computable_entry`, `computable_rat`, `computable_int`, `computable_point`). It also tries the definitions on small instances, shows that the problem of Theorem 1.1 is decidable for the empty set *S*, and proves that each of the problems is computably enumerable. The set `ASL₂` of Theorem 1.3 is the image of Mathlib's semidirect product (`range_toMatrix`).

## Where each result is

| Paper | Lean | File |
|-|-|-|
| The title | `mortalityUndecidable` | `TwoByTwo` |
| Theorem 1.1 | `fixedSetMortality` | `TwoByTwo` |
| Theorem 1.2 (a), (b), (c) | `rationalSemigroup` | `TwoByTwo` |
| Theorem 1.3 | `specialLinearSemigroup` | `SL3` |
| Corollary 5.5 | `registerReachability` | `TwoByTwo` |
| Mortality with one matrix of rank one (Section 2.1) | `mortal_iff_exists_product` | `Background/Semigroups` |
| The Collatz matrices (Section 2.1) | `collatzMortality` | `Collatz` |
| Problem (c) over the integers (Section 3) | `integerProjectiveReachability` | `TwoByTwo` |
| At most 4*r* + 8 matrices (Section 3) | `encard_S_le`, `fixedSetMortality_of_machine` | `TwoByTwo/Matrices`, `TwoByTwo` |
| Theorem 4.2 | `minsky` | `TwoByTwo` |
| Proposition 5.1 | `reduction` | `TwoByTwo` |
| The same for the paper's *S*, *T*, *u*, *v* | `halts_iff_mem`, `halts_iff_vector`, `halts_iff_form`, `halts_iff_mortal` | `TwoByTwo/Reduction` |
| Lemma 5.2 | `halts_iff_balanced`, `displacement_of_balanced` | `TwoByTwo/Walk` |
| Formula (5.2) | `unwrapped_path` | `TwoByTwo/Matrices` |
| Lemma 5.4, and (5.3) | `few_not_good`, `fixes_zero_iff_balanced` | `TwoByTwo/Ties` |
| Lemmas 5.6 and 5.7 | `ping`, `pong`, `switches_eq_three` | `TwoByTwo/Order` |
| Lemma 7.1, and (7.2) | `translation_blocks`, `sum_eq_zero_iff_carries` | `SL3/Digits` |
| Lemma 7.2 | `translation_pattern_iff_int` | `SL3/Carries` |
| Lemma 7.4 | `halts_tfae` | `SL3/Graph` |
| Lemma 7.5 | `basis_free` | `SL3/Free` |
| Removing the graph (Section 7.4) | `target_mem_iff` | `SL3/Wrappers` |
| Example 5.3 (the path, its length and the marks of phase 0) | `example_walk` | `Examples` |
| Remark 7.3 | `example_signs` | `Examples` |

To follow the proofs, start from [`TwoByTwo.lean`](MatrixMortality/TwoByTwo.lean) and [`SL3.lean`](MatrixMortality/SL3.lean).

## How it differs from the paper

The edges, constants and matrices are the paper's. The graphs have some isolated vertices in addition, because every triple (*q*, op, *q*′) is given its vertices, whether or not it is a rule. Four proofs take another route.

- Lemma 5.4, like Section 2.4, counts the sides of the upper convex hull of the leading marks, not the corners of a convex function.
- The step from (e) to (d) in Proposition 5.1 uses no invertibility. It allows the product in (d) to be empty, and so does the step from (d) to (a).
- Lemma 7.2 does not use Lemma 7.1 or the equations (7.2). The carries are read off from the translation parts of the tails of the product, which gives (7.6) to (7.8) without convergents.
- Lemma 7.5 is proved by ping-pong, without the theorems of Sanov and Stallings.

The results of other authors that the paper quotes for comparison, such as the decidable cases, are not formalized.

## Checking it

To check these proofs, run `python3 check.py matrix-mortality-undecidable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
