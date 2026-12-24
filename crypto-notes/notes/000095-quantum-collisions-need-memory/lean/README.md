# The Lean proofs

This folder proves that fast quantum collision finding needs memory. It has all five trade-offs of the paper's Table 1, algorithms that attain them, and the bounds at real sizes. It uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. Here is the main result:

```lean
def Tradeoff (a : ℝ) (solvable : (n : ℕ) → [NeZero n] → (T S : ℕ) → Prop) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ T ≥ 1, ∀ S ≥ 1, solvable n T S → (n : ℝ) ^ (a - ε) ≤ (T : ℝ) ^ 2 * S

def CollisionTradeoff : Prop :=
  ∀ p > 0, Tradeoff 1 fun N _ T S => ∃ (M : ℕ) (A : CollisionFinder M N), A.Within T S ∧ p ≤ collisionProb A
```

## What to read

[`Definitions`](CollisionMemory/Definitions.lean) has the model and the problems, and [`Statements`](CollisionMemory/Statements.lean) has the paper's results, in about 330 lines together. Besides Mathlib, they use the shared library's definitions of finite probability distributions (`Shared.Probability.Definitions`) and of quantum states, measurements and queries (`States`, `Mixed` and `Queries` in `Shared.Quantum.Definitions`).

Two shorter files show that the model is neither too narrow nor too weak. By [`Tests/Statements`](CollisionMemory/Tests/Statements.lean), it contains the algorithms of the textbooks, with unitaries, parallel queries, channels or printed output, at the same cost, and the main result is restated for the shared library's `QueryAlgorithm` (`tradeoff_for_unitaries`). By [`Attained/Statements`](CollisionMemory/Attained/Statements.lean), each problem of Table 1 can be solved on its curve. [`Tests/Sanity`](CollisionMemory/Tests/Sanity.lean) shows that the main result fails without the bound on the space (`space_needed`), that birthday search meets the hypotheses of the bounds at real sizes (`not_needsQueries`), and that the bound for many collisions fails without write-only output (`writeOnly_needed`). [`Main`](CollisionMemory/Main.lean) lists every statement with its proof.

| Paper | Lean | File |
|-|-|-|
| Theorem 3.3, and the size of its loss | `collision_bound`, `planted_bound`, `size_of_loss` | `OneCollision`, `BestLevels` |
| Corollary 3.4 | `collision_tradeoff`, `no_speedup_without_memory`, `distinctness_tradeoff` | `OneCollision`, `Distinctness` |
| Proposition 4.1 | `parallel_tradeoff` | `Parallel` |
| Proposition 6.18 | `large_domains` | `LargeDomains` |
| Theorem 7.2, Remark 7.3 | `many_collisions_bound`, `many_collisions_tradeoff`, `distinct_collisions_tradeoff` | `ManyCollisions`, `DistinctCollisions` |
| Proposition 8.1 | `claw_bound`, `double_encryption_bound`, `double_encryption_tradeoff` | `Claws`, `DoubleEncryption` |
| Theorem 9.1, Corollary 9.2 | `switching_bound`, `switching_tradeoff`, `collision_problem_tradeoff` | `Permutations` |
| Theorem 10.1, Corollary 10.2 | `closed_formula`, `fastest_needs_table` | `Explicit/ClosedFormula` |
| Tables 2 and 3 | `million_bits`, `real_sizes`, `above_cube_root` | `Explicit/RealSizes` |
| Table 1, third column | `table_and_search`, `many_collisions_attained`, `distinctness_attained`, `double_encryption_attained`, `switching_attained` | `Attained/` |

## Where the idea is

1. `Dial/Basic` says what a dial is, and `Clusters/` builds the dial for collisions.
2. Finding a collision takes a slope of order √*N* (`collision_le_slope`, in `Reaction/Slope`).
3. At a complex setting, a short computation has a bounded size, whatever its memory (`size_short`, in `Short`).
4. Summing over the memory multiplies that size by 2<sup>*O*(*S*)</sup> (`sum_over_memory`, in `Levels`). `Moments` and `Surroundings` control the collisions between segments.
5. By Bernstein's inequality, a segment adds only the logarithm of its size to the slope (`BoundedSegment.slope_le`, in `Dial/Segment`).
6. Segments are joined in groups, level by level (`join_segments` in `Levels`, then `Iteration`).

## Where Lean and the paper differ

- **Theorem 10.3 is not proved as printed.** Lean runs a recursion of the same shape with other constants, some larger and some smaller (`Climbs`). With Theorem 10.1 for one row, it gives the same bound on the queries in every row of Table 3, for probability 1/2 and any number of positions.
- **The proof is a variant, so it checks the results and not the printed lemmas.** One argument serves for both Section 6 and Section 10. Vectors in Fock space appear only through their inner products. A position that joins several clusters takes the largest of their values. The base case compares norms instead of expanding a Dyson series, and has the constant 2.81 where Lemma 10.8 has 2.01. Each file explains its own changes.
- **The model** has one memory and one kind of record entry for all times, coins with finitely many values, and any POVM at the end. None of this changes what an algorithm can do with given queries and space.
- **The bounds with *W* are for large sizes.** Those of Theorems 3.3, 7.2(a) and 9.1 and Proposition 8.1 improve on the bounds for unlimited memory only when the right side of the trade-off (*N*, *M* or *M*²) is above 2<sup>1500</sup>. Bounds at real sizes are proved for one collision only.
- **Two statements are stronger.** Corollary 3.4(i) and Proposition 4.1 hold for any number of positions, and a parallel round may apply any unitary that depends on its values.
- **Cited results are proved** where they are needed: Zhandry's theorem on small ranges and Markov's inequalities, in the shared library, and the bound of Chung, Fehr, Huang and Liao for parallel queries.
- **The matching algorithms** are counted in queries and space, not in time. They are in the paper's model, except that the one for a single collision uses only unitaries and the standard oracle. In that model a query may use the whole value at a position, which for double encryption is the whole permutation under one key. The algorithm for *k* collisions has write-only output, and the others keep no record. Ambainis's walk and the test for permutations are done as learning graphs. The algorithm for *k* collisions assumes *k* = *O*(*N*/lg² *N*), and the attack on double encryption assumes at least as many blocks as keys. On random inputs, success means a fixed positive probability or advantage.

To check these proofs, run `python3 check.py quantum-collisions-need-memory` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
