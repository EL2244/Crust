# Perfect matching has no small semidefinite program, in Lean

Every semidefinite formulation of the perfect matching polytope has size 2<sup>Ω(*n*)</sup>, already for graphs of degree three that a Turing machine prints in logarithmic space. This is proved here by the paper's argument, and so are all the paper's other theorems, propositions and corollaries, with the printed constants. **Nothing is assumed.** The results that the paper's proofs cite are proved too: semidefinite duality, Grigoriev's pseudo-expectation, the instances of Grigoriev and Schoenebeck, and (in the shared library) the expansion of the Margulis–Gabber–Galil graph.

## What to read

[Definitions](MatchingSDP/Definitions.lean) and [Statements](MatchingSDP/Statements.lean), about 300 lines together. Mathlib provides affine maps and subspaces, convex hulls, positive semidefinite matrices, simple graphs and Hamiltonian cycles. The shared library supplies the edge sets of Mathlib's matchings (`Shared.Algebra.Graphs.Defs`), multigraphs and their expansion (`Shared.Algebra.Graphs.MultigraphDefs`), degree on the cube (`Shared.Probability.Fourier.Definitions`) and Turing machines (`Shared.Complexity.Definitions.PolyTime`).

| In the paper | Statement | Proved in |
|-|-|-|
| Theorem 1.1, Corollary 6.1(a) | `PerfectMatchingBound`, `DegreeThreeBound` | [Matching](MatchingSDP/Matching.lean) |
| Theorem 5.3, Proposition 6.2 | `OddSetBound` | [Matching](MatchingSDP/Matching.lean) |
| Theorem 5.4, Remark 5.12 | `GadgetGraphBound`, `PerturbedBound` | [Matching/Rank](MatchingSDP/Matching/Rank.lean) |
| Corollary 6.1(b)–(e) | `TravelingSalesmanBound`, `StableSetBound`, `CorrelationBound`, `CutBound`, `ApproximateMatchingBound` | [Polytopes](MatchingSDP/Polytopes.lean) |
| The bounds are tight, even among linear formulations | `UpperBounds`, `LinearIsSemidefinite` | [UpperBounds](MatchingSDP/UpperBounds.lean) |
| Proposition 7.1 | `PatternMatrixBound` | [Pattern](MatchingSDP/Pattern.lean) |
| Corollary 7.2 | `Max3XorBound`, `Max3SatBound`, `Max3SatRatioBound` | [MaxCSP](MatchingSDP/MaxCSP.lean) |

[Sanity](MatchingSDP/Sanity.lean) tests the definitions. The cube has a formulation of size 2*n*, the disc one of size 2, and bipartite matching on 2*n* vertices one of size *n*². The slack matrix has psd rank at most 2<sup>*n*</sup>. Max-3SAT, with three distinct variables in each clause, has an exact relaxation of size 2<sup>*n*</sup>, and one of polynomial size with the ratio 7/8. Each level of the sum-of-squares hierarchy, from degree 4 on, is a relaxation. The bound for *K*<sub>*n*</sub> also holds for programs with free variables beside the matrix, for programs whose optimum is not attained, and for programs that take the costs through any affine objective and lose a constant factor. Rothvoss's theorem follows from it.

## The proof

The central result is the theorem `lifting` in [Lifting](MatchingSDP/Lifting.lean). It is Section 5.6 for every gadget that hides its bits, and Theorem 5.4 and Proposition 7.1 both follow from it.

| Step | In the paper | Module | Name |
|-|-|-|-|
| A formulation is a proof | Lemma 5.2 | `Formulations/Factorization` | `HasFormulation.hasPsdFactorization` |
| Squares cannot see parity | Lemma 5.6 | `Grigoriev`, `Matching/Tseitin` | `exists_tseitin_pseudoExpectation` |
| The slack counts the failed equations | Lemma 5.7 | `Matching/Embedding` | `card_leaving`, `slack_eq_viol` |
| Decoys hide the bits | (5.1), Lemma 5.8 | `Decoys`, `Matching/Gadget` | `sum_planted_sub_sq_le`, `ex_hide_sq_le`, `ex_hide_sub_sq_le` |
| Size bounds norm | Lemma 5.9 | `Lifting/Rescaling` | `HasPsdFactorization.rescale` |
| Square roots merge close matrices | Lemmas 5.10, 5.11 | `Lifting/SquareRoots` | `norm_sub_sq_le`, `exists_merge` |
| Averages and roots in turn | Steps 1, 2 | `Lifting/Alternation` | `Gadget.Hides.round`, `exists_merged` |
| A sum of squares | Step 3 | `Lifting/SumOfSquares` | `exists_sum_of_squares` |
| Its terms of high degree are small | Step 4 | `Lifting/HighDegree` | `IsPseudoExpectation.almost_nonneg` |
| Explicit graphs of degree three | Lemma 5.5, Proposition 6.2 | `Graphs`, `LogSpace` | `exists_admissible`, `hardGraph_degree_le`, `hardGraph_computableInLogSpace`, `hardGraph_psdRankAtLeast` |

## Where Lean and the paper differ

- The expander is the bipartite Margulis graph of degree 8 itself, not the eighth power that Lemma 5.5 takes. The paths that lower the degree to three are joined one after another, and the last of them does the work of the padding.
- Lemmas 5.2 and 5.9 deal with singular matrices in other ways, and the reduction to tours places its spare cities differently. Each file says how.
- The upper bound for matching comes from a dynamic program, so Edmonds' description of the polytope is neither used nor proved.

The results of other authors that the paper only reports (in Sections 1, 3, 4, 5.1 and 6), its remark in Section 4 that Corollary 7.2 extends to other predicates, and its informal discussion of why the argument fails for bipartite graphs and of the constant, are not formalized.

To check these proofs, run `python3 check.py matching-no-small-sdp` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
