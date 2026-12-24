# A worst-case to average-case reduction for 3SUM, in Lean

The paper's reductions, for sums and for graphs, are proved here end to end, both for word-RAM programs and for Boolean
circuits. Costs are numbers of machine steps and of gates. The first statement to read is `Main`: if a zero triple is
found in a random list with constant probability at the cost *n*<sup>2−ε</sup>, then 3SUM is solved on every list at the
cost *N*<sup>2−ε′</sup>, for all ε′ < ε/6. The proofs use Lean 4.34.1 and Mathlib.

One published result is used without proof: thin matrix products take nearly quadratic time up to the exponent 0.321
(Vassilevska Williams, Xu, Xu and Zhou). It is the visible hypothesis `ThinProducts 0.321` of `ShortestPaths`, which
turns the solver's saving ε into ε/21. The statements for Section 7 take any positive exponent of thin products, and the
weaker 0.14 is proved here. So Theorem 3.1 with ε/45 in the place of ε/21 assumes nothing, and neither do the statements
on sums.

## What to read

To trust the theorems, read `Definitions/Algorithms`, `Definitions/Problems` and `Statements` in `AverageThreeSum`,
about 430 lines. Beyond Mathlib, they use the shared library's definitions of finite distributions, circuits, the word
RAM, rates of growth and tensor rank.

| Paper | Statement | Proof |
|:-|:-|:-|
| Theorem 1.1 | `Main` | `main` |
| Its variants in Section 1 | `MainForXor`, `MainForDistinguishers` | `main_for_xor`, `main_for_distinguishers` |
| One chance in sixteen | `OneInSixteen` | `one_in_sixteen` |
| Inequality (1.1) | `Wedge` | `wedge` |
| Theorem 3.1 | `ShortestPaths` | `shortest_paths` |
| The same with ε/45, outright | `SomeThinProducts`, `ShortestPathsOutright` | `some_thin_products`, `shortest_paths_outright` |
| Theorem 5.3, Corollary 5.4 | `Xors`, `Sums` | `xors`, `sums` |
| Remark 6.10 | `PlantedSearch` | `planted_search` |
| Theorem 7.2, Corollary 7.3 | `PlantedTriangles`, `Triangles` | `planted_triangles`, `triangles` |
| Remark 7.4 | `OtherDistributions` | `other_distributions` |
| Remark 7.8 | `PlantedCliques`, `Cliques` | `planted_cliques`, `cliques` |

The definitions are tested. In both models the textbook algorithms solve each kind of random problem, at a modulus near
*n*<sup>3</sup> (`Sanity/Solvers`). No program solves 3SUM at a sublinear exponent (`Wedge/MustRead`). Guessing without
reading the input fails, the distances in a small graph with a negative edge come out right, the hypotheses of
`Triangles` and `Cliques` hold together for the textbook solver, and `Reduces` can fail (`Sanity/Problems`). Different
values are written as different strings of bits (`Sanity/Faithful`). The hypothesis on matrix products holds at 0,
fails above 1, and holds at 1 exactly if ω = 2 (`Sanity/ThinProducts`).

## The proof

The idea is in `Method/Copies`, which is free of costs. `Sums` and `Graphs` put the steps together.

| Step | Sums | Graphs |
|:-|:-|:-|
| Any solver searches for a target | Lemma 6.9: `IsListProblem.searches` | `IsCliqueProblem.findsPlanted`, `SolverAt.searchesCliques` |
| Residues become vectors | Lemma 6.11: `Searches.of_residues` | the same |
| Almost no table is bad for the solver | Lemma 6.4: `ReadsRarely.ex_exp_le` | Lemma 7.6: `redrawing_misses` |
| The solver lists every zero | Lemma 6.7: `Searches.listsTriples` | Lemma 7.7: `Searches.listsCliques` |
| The total is easy to count | Lemma 6.3: `fast_convolution` | `Thin.fast_candidates` |
| Count and subtract | Proposition 6.6: `ListsZeros.clearsTable` | Proposition 7.5: `ListsZeros.solvesCliques` |
| Choose the number of copies | Proposition 6.8: `Saves.solvesTables` | `Searches.solvesCliques` |
| Convert the worst-case input | Lemma 6.2: `SolvesTables.vectors`, `SolvesTables.integers` | `SolvesCliques.reliably` |

The algorithms are built once for both models, with the cost calculus of the companion project `merkle-puzzles-from-3sum-apsp`. That project
also supplies sorting (Fact 6.1), carries, and the reduction from shortest paths to triangles. None of it has to be
trusted.

## Where the Lean differs from the paper

**The statements.**

- Theorems 5.3 and 7.2 and Remark 7.8 are stated in exponents, so the polylogarithmic precision of Theorem 5.3(a) is
  lost, and its vectors have *O*(log *N*) bits. The lengths are tied by *n* = ⌊*N*<sup>ι</sup>⌋ for a rational ι.
  Success carries over length by length (`Reduces`): for a solver that keeps its cost at all large *n*, success at one large *n* gives success at every *N* that is tied to it.
- The statements give an algorithm for each solver. They do not speak of one procedure with an oracle, or of one-sided
  error. Conclusions hold for all large *N*.
- The corollaries ask that the order of the solver's group be computable in time *O*(*n*). Here the theorems ask this
  too, even for circuits. The order need only lie between *n*<sup>3−*o*(1)</sup> and *n*<sup>ρ+*o*(1)</sup>, which is
  more general.
- In place of the last sentence of Remark 6.10, finding the planted triple is one of the problems of Theorem 5.3.
- The exponent of thin products is defined by tensor rank over the rationals, and the algorithm is derived from that.
  Section 7 would also accept a better exponent that circuits of another kind might reach. The exponent 0.14 is not in
  the paper. It is a weak form of a theorem of Coppersmith (`Graphs/Coppersmith`).
- A randomized circuit tosses fair coins, although the paper allows any distribution on circuits. A program reads one bit to a word, and stays within its time bound on every input and for all its random draws.

**The proofs.** The lemmas of Part II are proved in the form that the theorems need, with costs
*N*<sup>*a*+*o*(1)</sup> and simpler constants. The files say where they take another route. For instance, integers
are written in a base of about log *N*, the solver's group may be smaller than the table, and Lemma 6.4 is a bound on
an exponential moment.

**Not formalized** is the discussion in Section 4, including its remark on Arthur–Merlin proofs.

To check these proofs, run `python3 check.py 3sum-worst-to-average` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
