# Nonzero permanents and the List 1-2-3 Conjecture, in Lean

This project proves the List 1-2-3 Conjecture, the counting criterion, the splitting theorem, and every other numbered theorem and corollary of the paper. It uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. Of the results that the paper quotes, the Combinatorial Nullstellensatz and Hall's theorem come from Mathlib, and the bound on the number of edges of a planar graph is proved in the shared library.

## What to read

To trust the results, read [Definitions](List123/Definitions.lean) and [Statements](List123/Statements.lean), about 300 lines in all. Each statement `FooBar` is proved by the theorem `foo_bar`; `CriterionOver` and `SplittingOver`, which take the field as an argument, serve only to state others. The three main theorems use only these definitions and Mathlib's graphs, matrices, determinant and permanent. Two applications also use a definition from the shared library. A multigraph is a family of edges with two ends each (`Shared.Algebra.Graphs.MultigraphDefs`, as far as `degree`). A planar graph is one that can be drawn with continuous arcs that do not cross (`Shared.Algebra.Graphs.PlanarDefs`); as a test, K₄ is proved planar and K₅ not. [Sanity](List123/Sanity.lean) and [Sharpness](List123/Sharpness.lean) compare the other definitions with the usual wording, and try them on small objects that meet the hypotheses or fail the conclusions.

To see the idea, read [Routes](List123/Identity/Routes.lean) and [AllRoutes](List123/Identity/AllRoutes.lean) for why a matrix splits, and [Criterion](List123/Criterion.lean) for writing every row twice.

| In the paper | In Lean | Proved in |
|-|-|-|
| Theorem 1.1; weights 1, 2, 3; the algebraic form | `ListOneTwoThree`, `OneTwoThree`, `AlgebraicOneTwoThree` | OneTwoThree |
| Theorem 1.2, Corollary 4.2, Lemma 4.3 | `CountingCriterion`, `GeneralCriterion`, `MonomialSuffices` | Criterion, Nullstellensatz |
| Theorem 1.3 | `SplittingTheorem` | Splitting |
| Their bounds are exact, and characteristic zero is needed | `IsolatedEdgesFail`, `TriangleNeedsThree`, `CriterionIsSharp`, `FailsModuloPrimes` | Sharpness |
| The triangle and Figure 1 | `triangle_cancels`, `triangle_written_twice` | Triangle |
| Lemma 2.1 | `sum_demand_le` | GraphCount |
| Theorem 4.1 | `RefinedSplitting` | Refined, Identity/ReadingOff |
| Lemmas 5.1 and 5.2 | `lower`, `raise` | Identity/Steps |
| Lemma 5.3 | `linearIndependent_frac`, `brion_vergne` | Identity/Independence, Identity/BrionVergne |
| Lemma 5.4 | `safe_route`, `canExchange_of_hall` | Identity/Routes, Refined |
| The identity (3.1) | `exists_identity` | Identity/AllRoutes |
| Theorem 6.1 and Yu's other form; Kahn and Yu; Tarsi and Shader | `NonzeroPermanent`, `SaxtonYu`, `KahnYu`, `TarsiShader` | Applications/Permanents |
| Theorem 6.1 is exact, and false modulo a prime | `nonzero_permanent_is_sharp`, `not_hasFullPermanentRank_allOnes` | Sharpness |
| Corollary 6.2 | `ForbiddenOutDegrees`, `EvenDegrees` | Applications/Orientations |
| Corollary 6.3 | `AdditiveColorings`, `BoundedDegreeLists` | Applications/Additive |
| Seven labels for planar graphs | `PlanarListsOfSeven`, `PlanarOneToSeven` | Applications/Planar |
| Corollary 6.4; the example in characteristic 3 | `AlonTarsiNumbers`, `cube_in_characteristic_three` | Applications/AlonTarsi, Sanity |
| Corollary 6.5 | `OutsideAForest` | Applications/Forest |
| Corollaries 6.6 and 6.7 | `WeakHypergraphWeighting`, `UniformOneTwoThree`, `StrongHypergraphWeighting` | Applications/Hypergraphs |
| The example of Bennett et al. | `StrongWeightingIsSharp` | Sharpness |

## Where the proofs differ from the paper's

- Section 5 is carried out for any spanning family of nonzero forms. Hall's condition enters only through the exchange that it allows (`CanExchange`). Lemmas 5.1, 5.2 and 5.4 say which factors a denominator may have, without naming one denominator.
- The differential forms of Lemma 5.2 are evaluated on vectors, so there is no exterior algebra.
- Lemma 5.3 is first proved for the bases without broken circuits, whose fractions span all the others (`IsBasis.frac_mem_span`). For these the theorem of Brion and Vergne follows by comparing degrees along a curve, in place of iterated residues.
- The space V of Section 5.6 is enlarged to all functions killed by some nonzero differential operator.
- The count for Corollary 6.7 hands out tokens, as in Lemma 2.1.

## What is left out

The geometric sketch of Appendix A, the two identities for the triangle in Section 3, and the remarks on characteristics 2 and 3 among the open problems are not formalized.

To check these proofs, run `python3 check.py list-1-2-3-conjecture` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
