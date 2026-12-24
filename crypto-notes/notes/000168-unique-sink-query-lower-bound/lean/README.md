# Finding the sink of a cube, in Lean

This project proves the theorems of the paper for randomized and quantum algorithms, and keeps the paper's constants unchanged. It uses Lean 4.34.1 and Mathlib, and assumes nothing. Theorem 1.1 is `QueryBound findSink`, where

```lean
def QueryBound (problem : ∀ n, Problem n) : Prop :=
  ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∃ μ : Law (problem n).Input,
    NeedsQueries μ (n ^ ((1 / 16 - o n) * logb 2 n))
```

The inputs of `findSink n` are the acyclic unique sink orientations of the *n*-cube, and `NeedsQueries μ B` says that every randomized or quantum algorithm that succeeds on `μ` with probability above 1/*n* makes at least *B* queries.

## What to read

To trust the results, read [`Definitions.lean`](UniqueSink/Definitions.lean) and [`Statements.lean`](UniqueSink/Statements.lean), about 250 lines. They do not mention the construction. Beyond Mathlib, they use three notions of the shared library:

- finite distributions, `Law`, in [`Probability/Definitions`](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean);
- decision trees, `QueryAlg`, in [`Cryptography/Definitions/Queries`](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Cryptography/Definitions/Queries.lean);
- quantum query algorithms, `QueryAlgorithm`, in [`Quantum/Definitions/Queries`](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean), with the states and operators of [`Quantum/Definitions/States`](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/States.lean).

The theorems are in [`Main.lean`](UniqueSink/Main.lean).

| In the paper | In Lean |
|-|-|
| Theorem 1.1, queries | `sink_needs_queries` |
| The same in the worst case, with 1/17 in place of 1/16 − o(1), for deterministic algorithms and for those that succeed two times in three on every cube | `sink_needs_queries_in_worst_case` |
| The remarks after it, on expected queries and pivot rules | `sink_needs_expected_queries`, `pivot_rules_are_slow`, `pivot_rules_with_adaptive_looks` |
| Theorem 1.2, rounds | `sink_needs_rounds` |
| Theorem 1.3, objective functions | `values_do_not_help` |
| Theorem 6.1, the explicit bound | `explicit_bounds` |
| Section 7: jumping solves the hard cubes in *n*<sup>(log *n*)/8 + 1</sup> steps | `hard_cubes_yield_to_jumping` |

[`Examples.lean`](UniqueSink/Examples.lean) tests the definitions.

- *Cubes.* The definition of a unique sink orientation is equivalent to Szabó and Welzl's criterion. It rejects a 3-cube with one sink overall but two on a square, and it admits one with a cycle. A single block with a decoy gives the targets of Figure 1.
- *Algorithms.* The answers determine the input, and in each model some algorithm with 2<sup>*n*</sup> queries always finds the sink or the minimum. Random-Edge, jumping and Grover's search are algorithms of the models, and quantum rounds contain single and parallel queries. The classical bounds on queries, rounds and expected queries also hold for coins from any probability space.
- *Numbers.* By Theorem 6.1, *n*<sup>2</sup> queries fail more often than not at *n* = 2<sup>52</sup>, and at *n* = 2<sup>54</sup> if they are quantum.

## The proof

| Module, with its folder | Section | Main steps |
|-|-|-|
| [`Construction`](UniqueSink/Construction.lean) | 3, and what one run does | `run` and `Instance.script` (3.2), `survives_run` (4.1), `Instance.writes` (first claim of 5.2), `Phase.Fails.many_persistent` and `Phase.Passes.many_persistent` (5.3), `Phase.hidden` (5.4) |
| [`UniqueSinks`](UniqueSink/UniqueSinks.lean) | 4 and 6.3 | `exists_witness_of_history_lt` (4.2), `isUniqueSinkOrientation` (4.3), `progress` and `isAcyclic` (4.4), `descent_value` |
| [`Prediction`](UniqueSink/Prediction.lean) | 5 | `pr_not_survives_le` (5.5), `releaseTime` (5.6), `holds` (5.7) |
| [`LowerBounds`](UniqueSink/LowerBounds.lean) | 6 | `HoldsOut.resists` and `Parameters.resists` (6.2), `cubes_resist`, `eventually_parameters` |
| [`Jumping`](UniqueSink/Jumping.lean) | 7 | `Instance.jump_reaches_sink` (7.1, for every instance) |

## Where the Lean and the paper differ

The cubes are the paper's, with different bookkeeping. The procedure is unrolled into a tree of blocks, and Section 4 is proved for every tree that does not overwrite a light block. A heavy block becomes a witness set at once. Histories record a test after each completed write, including the last, and are ordered with the sink first. As a result, the objective function takes values other than the paper's, but it induces the same orientation.

The two cases of Lemma 5.3 are added up inside the induction of Proposition 5.7. The parameters of Theorem 1.1 come from those of Theorem 1.2 as γ goes to zero. Proposition 7.1 is proved by induction on the phases, and not by counting prefixes.

The bounds on expectations apply to classical algorithms, because here, as in the paper, a quantum algorithm makes a fixed number of queries. A computation in [the code](../code) shows that the bound first passes *n*<sup>2</sup> near *n* = 2<sup>51</sup>. That computation, the experiments on the Holt–Klee condition and the cited upper bounds are not formalized.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py unique-sink-query-lower-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
