# Monotone circuits for perfect matching, in Lean

All the results of the paper are proved: the bound 2<sup>Ω(n)</sup> for perfect matching, also on a graph of degree three that a Turing machine writes down in logarithmic space, its consequences for clique and span programs, the matching upper bounds, and the lifting theorem. The proofs use Lean 4.34.1 and Mathlib, and nothing is assumed beyond Lean's three standard axioms. The theorems that the paper's proofs cite are proved too, in the form in which they are used: Hall's theorem in Mathlib, the bound 7.3 on the eigenvalues of the Margulis–Gabber–Galil graph in the shared library, and Reingold's theorem here.

## What to read

[Definitions.lean](MonotoneMatching/Definitions.lean) and [Statements.lean](MonotoneMatching/Statements.lean), about 270 lines together. Perfect matchings, degrees, connected components, cliques and linear spans are Mathlib's. Turing machines and logarithmic space, circuits with negations, and resolution come from the shared library.

| Paper | Statement | Theorem |
|:-|:-|:-|
| Theorem 1.1 | `MatchingLowerBound`, `DegreeThreeLowerBound` | `matching_lower_bound`, `degree_three_lower_bound` |
| Theorem 4.1, Proposition 4.9 | `SeparationLowerBound` is part (a), and (b) follows on the same graph | `separation_lower_bound`, `DecidesWithin.separates` |
| Size O(n 2<sup>n</sup>), and polynomial size with negations | `MatchingUpperBound`, `MatchingWithNegations` | `matching_upper_bound`, `matching_with_negations` |
| A function of N bits that needs 2<sup>Ω(N)</sup>, that of Corollary 5.2; none needs more | `ExplicitFunction`, `EveryMonotoneFunction` | `explicit_function`, `every_monotone_function` |
| Corollary 5.1 | `CliqueComplexity` | `clique_complexity` |
| Corollary 5.2, and even components | `SimplerQuestionsAreEasy`, `SimplerQuestionsLowerBound` | `simpler_questions_are_easy`, `simpler_questions_lower_bound` |
| Proposition 5.3 | `LiftingTheorem` | `lifting_theorem` |

As in the paper, the size of a circuit includes its input gates (without them, one OR gate would decide 2-clique). [Sanity/](MonotoneMatching/Sanity) tests the definitions. The circuits decide exactly the monotone properties, and translate to and from the shared library's circuits of fan-in two. Matching is easy for them on some graphs of degree at most three. The graphs with a surplus (`HasSurplus`) are those that the circuit must reject in Theorem 4.1(a). Some monotone functions have no span program with one vector for each variable. A circuit of fan-in two is a rectangle-dag of the same size for its Karchmer–Wigderson problem. Rectangle-dags exist for unsatisfiable CNFs and are small for some of them, and some 3-CNFs meet the hypothesis of the lifting theorem.

## The proof

It is the paper's. Start with [Lifting/Labeling.lean](MonotoneMatching/Lifting/Labeling.lean), where a small circuit catches the liar, and then read [Graph/BlowUp.lean](MonotoneMatching/Graph/BlowUp.lean) and [LowerBound.lean](MonotoneMatching/LowerBound.lean), which put the pieces together.

| Paper | File | Theorem |
|:-|:-|:-|
| Removal as in Section 2.5 | Removal/Counting | `removal_by_counting` |
| Lemma 3.1, averaging | Lifting/Averaging | `averaging` |
| Lemma 3.2 | shared library, Removal/Contraction | `Law.shearer_klDiv`, `Contracts.pi` |
| Lemmas 3.4 to 3.6, removal | Removal/Halfway, Decoys, AllowedValues | `IsHalfway.hasRemoval`, `hasRemoval_tableWith`, `hasRemoval_tableIn` |
| Lemma 3.7 | Lifting/Approximation | `approximable_of_conditions` |
| Lemma 4.2, expansion and logarithmic space | Graph/Expander, LogSpace/Torus | `expands_walk`, `LogPoint.walk` |
| Lemma 4.3, the liar's strategy | Graph/Strategy | `Expands.exists_liar` |
| Lemma 4.4, the walk | Lifting/Walk | `Liar.no_labeling` |
| Lemma 4.5 | Graph/Encoding | `violates_of_leaves` |
| Lemmas 4.6 and 4.7 | Graph/Conditions | `approximable_encodePos`, `approximable_encodeNeg` |
| Proposition 4.8 | Lifting/Labeling, Graph/BlowUp | `Hiding.size_gt`, `design_hard` |
| Proposition 4.9 | Graph/DegreeThree | `HardToSeparate.split` |
| Reingold's theorem | LogSpace/Reingold, Consequences/SpanInLogSpace | `LogPred.reachable`, `connectivity_mem_logSpace` |

## Where Lean and the paper differ

- Two statements are stronger. The lifting theorem needs no bound on the width of the clauses, and Corollary 5.2(a) and (b) hold for all bipartite graphs.
- Corollary 5.2 is stated twice. `SimplerQuestionsAreEasy` reads a graph as its adjacency matrix. `ExplicitFunction` reads N bits, one for each edge of the graph for n = ⌊N/3⌋, with any spare bits unused.
- As the front page recalls, matching is decided in polynomial time; this is `matching_polyDecidable`.
- The lengths of the tables are chosen in the paper's order but have other values, as do some constants in Lemmas 3.1, 4.6 and 4.7. The remark on how large the gadget is has no counterpart.
- Lemma 3.1 assumes its first bound for each value and its second for each pair of values, for all real functions, and it gives a conical junta for each degree with a bound on the error. Lemmas 4.6 and 4.7 state the conclusion of Lemma 3.7, not its three conditions.
- In Lemmas 4.3 to 4.5 the violated edge is fixed by the gate and the positive input, where the paper names its two ends. Part (c) of Lemma 4.3 says that the answers we hold never force a given edge to be violated, so 4k answers are enough in part (b).
- The closed hole has blocks and tables like any other node. The graph also joins different blocks of one node, and it is enlarged to a union of perfect matchings before its vertices are split into paths.
- Lemma 3.5 reveals each decoy independently, as Section 2.5 does. So Shearer's inequality, Lemma 3.2(a), is needed only in a case that part (b) covers.
- Corollary 5.1 uses one reduction, not two, and its parts may be empty.
- Reingold's theorem is proved by the derandomized squaring of Rozenman and Vadhan.

To check these proofs, run `python3 check.py matching-monotone-exponential` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
