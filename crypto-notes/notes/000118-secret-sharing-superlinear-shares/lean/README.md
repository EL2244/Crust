# Secret sharing needs superlinear shares, in Lean

Both theorems of the paper are proved in full, in Lean 4.34.1 with Mathlib, and with nothing assumed.

- Some access structures on *n* parties need shares of Ω(*n* log *n* / log log *n*) bits on average, and an explicit family needs Ω(*n* log *n* / (log log *n*)²). The scheme is any family of jointly distributed random variables with finite range. With a one-bit secret, it may have correctness error δ and privacy error ε, where 2δ + ε < 1, and the bounds hold already for the entropy of the shares.
- For points and lines in the real plane, the shares total at least one secret for each edge. So some explicit bipartite graphs have information ratio Ω(*n*<sup>1/3</sup>).

"Explicit" means what it does in the paper: a Turing machine decides membership, or writes down the graph, in polynomial time.

## What to read

To trust the main results, read [Definitions](SuperlinearShares/Definitions.lean) and [Statements](SuperlinearShares/Statements.lean), about 180 lines together. Graphs, lines and logarithms are Mathlib's. Finite distributions, entropy and polynomial time come from the shared library, in `Shared.Probability.Definitions`, `Shared.Probability.Entropy.Definitions` and `Shared.Complexity.Definitions.PolyTime`, with the machine and the encoding that it imports. [SideStatements](SuperlinearShares/SideStatements.lean), with [Structures](SuperlinearShares/Structures.lean), has the smaller results and tests of the definitions, and [Sanity](SuperlinearShares/Sanity.lean) has examples that meet the hypotheses, such as the grid, and examples that fall below the bounds, such as complete bipartite graphs. Each statement is proved by the theorem of the same name in lower case, and [Main](SuperlinearShares/Main.lean) imports them all.

| Paper | Statement |
|-|-|
| Theorem 1.1, with Remark 11.2 (any secret) | `SuperlinearBound`, `ExplicitBound` |
| Theorem 10.1 | `SuperlinearBoundWithErrors`, `ExplicitBoundWithErrors` |
| Theorem 1.2, Theorem 12.1, Corollary 12.2 | `PointsAndLinesInBits`, `PointsAndLines`, `HardGraphs` |
| The condition 2δ + ε < 1 is necessary | `GapIsNecessary` |
| Propositions 10.2 and 11.1 | `LatinSquareBound`, `SlicesSuffice` |
| Remarks 12.4, 12.5 and 12.6 | `PointsAndLinesWithErrors`, `BipartiteUpperBound`, `ForbiddenGraphsAreCheap` |
| Randomized dealers give schemes (Section 9.2) | `DealersGiveSchemes`, `DealersGivePerfectSchemes`, `DealersKeepSizes` |
| Tests of the definitions | `SchemesExist`, `PerfectIffNoErrors` |

## The proofs

| Step | Paper | Name | File |
|-|-|-|-|
| The hard access structures | Definition 10.3 | `tableStructure`, `sumStructure` | Selectors/Tables |
| Tables of different sizes do not interfere | Lemma 10.4 | `tableStructure_authorized_iff`, `sumStructure_authorized_iff` | Selectors/Embedding, Explicit |
| Few corrections make a model right about most coalitions | Lemma 10.8 | `boosting` | Dependence/Boosting |
| Weakly dependent shares compress the table | Lemma 10.8 | `compression`, `Record.card_le` | Dependence/Compression |
| Coalitions outnumber pairs | Lemma 10.9 | `exists_design` | Dependence/Design |
| A random table forces dependence | Section 3 | `random_table_forces_dependence` | Dependence/RandomTable |
| Short shares are weakly dependent | Lemma 10.7 | `Polymatroid.ex_dependence_le` | Selectors/Staircase |
| So some table needs long shares | Lemmas 10.11, 10.12 | `exists_hardTable` | Selectors/HardTable |
| The two kinds of table | Theorem 10.1 | `superlinear_bound_with_errors`, `explicit_bound_with_errors` | Superlinear, Explicit |
| Membership by dynamic programming | Lemma 10.5 | `polyDecidable_sumStructure` | Selectors/Membership |
| A step of one secret's length | Lemma 9.6 | `Scheme.IsNearlyPerfectFor.step` | Basic/Step |
| The sweeps count every edge separately | Lemma 12.3 | `Drawing.edges_le` | Plane/Sweeps |

The staircases and the sweeps are proved for every polymatroid, so they visibly use only Shannon's inequalities.

## Where Lean and the paper differ

- In Lemma 10.8, one corrected model serves all the sets that are not exceptions, and the function that a record describes is not cut into level sets.
- The constants inside the proof are cruder. Lemma 10.7 loses a factor of 4, and Lemma 10.8 has error 4η in place of 3η. Lemma 10.11 is proved with probability 1/2 in place of 1 − o(1), and Lemma 10.12 with a constant about 18 times smaller, so the paper's figure for where the bound overtakes the linear one is not checked. Theorem 10.1 only says that a constant exists.
- Lemma 12.3 is proved for the wedges of the plane, but not for abstract nested sets.
- Remark 12.4 is stated for Theorem 12.1. For the grid and the Latin square, the lemmas `gridGraph_entropy` and `latinSquare_entropy` bound the total.
- The coordinates of the grid start at 0. Remark 12.6 is stated for a one-bit secret.
- Remarks 11.3 and 11.4, which use protocols of Applebaum and Arkis and of Ball, Podolskii and Prior to explain limits of the method, are not formalized. Neither is cited background, such as Csirmaz's ceiling. No proof uses them.

To check these proofs, run `python3 check.py secret-sharing-superlinear-shares` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
