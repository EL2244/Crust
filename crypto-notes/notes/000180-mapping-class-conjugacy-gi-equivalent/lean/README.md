# Conjugacy of mapping classes is equivalent to graph isomorphism, in Lean

This folder proves both theorems of the paper, for closed and for punctured surfaces, with running times counted in steps of a Turing machine. **They have no hypotheses**, and use no axioms beyond Lean's standard three. The surface topology and the algorithms that the paper cites are proved as far as they are needed. Only the corollary on time *n*<sup>O(log *n*)</sup> assumes anything: it imports the test from note 000178 on graph isomorphism, with two published consequences of the classification of finite simple groups. `Schreier` says that the outer automorphism group of a finite nonabelian simple group is solvable (Dixon and Mortimer, *Permutation Groups*, Appendix A). `Cameron` says that a primitive group of degree *m* has order *m*<sup>O(log *m*)</sup>, unless it lies between *A*<sub>*k*</sub><sup>*r*</sup> and *S*<sub>*k*</sub> ≀ *S*<sub>*r*</sub> in their action on tuples of subsets (Maróti, *On the orders of primitive groups*, Theorem 1.1, without the constants).

## What to read

[Definitions](MappingClasses/Definitions.lean), [TwistWords](MappingClasses/TwistWords.lean) and [Statements](MappingClasses/Statements.lean) have about 400 lines together. The project uses Lean 4.34.1 and Mathlib, which supplies the cyclic orders, groups and graphs. Our shared library adds Turing machines, codes and polynomial time (`TuringMachine`, `Encoding` and `PolyTime` in `Complexity/Definitions`), and the number of cycles of a permutation (`Algebra/Groups/Defs`). It proves that `PolyTime` is the same as Mathlib's polynomial time (`polyTime_iff_tm2`). The corollary's hypotheses are in `GraphIsomorphism/Classification`.

No homeomorphism appears. Three classical descriptions serve as definitions:

- A mapping class of a punctured surface is given by its action on the cusps of the universal cover (Dehn, Nielsen and Baer).
- A class of a closed surface is a class of the once-punctured surface, known by its outer action on the fundamental group of the closed surface (Baer).
- A class is pseudo-Anosov if it has infinite order and no curve has a finite orbit (Thurston).

[Sanity](MappingClasses/Sanity.lean) tests them. For instance, deck transformations are Möbius transformations, every punctured surface of negative Euler characteristic occurs, a figure eight is not a curve, the once-punctured torus has the group SL₂(ℤ), the group of a closed surface is a subgroup of index two in Out(π₁), Birman's sequence is exact, pseudo-Anosov classes exist, and the coordinates determine the class.

## Where each result is proved

The theorems are in [Main](MappingClasses/Main.lean).

| Paper | Lean |
|-|-|
| Theorem 1.1(a) | `equivalent_to_graph_isomorphism` |
| Theorem 1.1(b) | `bounded_genus`, and `polyTime_of_genus_le` in `Sanity/Languages` |
| Theorem 1.1(c) | `periodic_or_pseudoAnosov` |
| Time *n*<sup>O(log *n*)</sup> | `quasipolynomial` |
| Words as input | `words_to_coordinates`, `products_to_coordinates`, `hard_for_words`, and `words_reduce_to_graph_isomorphism` in `Sanity/Languages` |
| Theorem 4.1 | `closed_surfaces` |
| Theorem 8.10(a) and (c) of note 000179 on braids | `punctured_surfaces` |

[Comparison](MappingClasses/Comparison.lean) shows the algorithm in a page, and [Guide](MappingClasses/Guide.lean) is a map of the rest. The paper's main idea is in [Graphs](MappingClasses/Graphs.lean), whose first four files need no topology. The statements below use definitions from the proof. Their algorithms represent a class by a lift, stored in a code of its own, and `exists_traceClass` and `ptime_codeOfClass` in `Tracing/Classes` convert between lifts and coordinates in polynomial time.

| Paper | Lean | File |
|-|-|-|
| Lemma 7.3: a periodic piece allows all that it could | `exists_conjugates_iff_of_isPeriodic` | `Periodic/Classification` |
| Lemma 7.4: Nielsen's invariants | `canFind_invariants`, `canFind_rotationType` | `Periodic/Algorithm` |
| Lemma 7.5: screw numbers, without the bound 4*m*² | `canFind_twistsBy` | `Cutting/Screws` |
| Lemma 7.7: conjugacy is matching of ends | `exists_conjugates_iff_matches` | `Gluing/Main` |
| The same on closed surfaces | `exists_closedConjugates_iff_matches` | `Closed/Pieces/Criterion` |
| Cyclic groups are 2-closed | `exists_pow_of_pairwise` | `Graphs/Dials` |
| Section 7.4: from pieces to graphs | `canFind_graphs` | `Graphs/Main` |
| Proposition 7.8: few cycles, for classes in pieces | `exists_timesPoly_test` | `Trees/Main` |
| Lemma 8.5(d), once the puncture lies on a curve of the system | `canFind_closedDissects` | `Closed/Pieces/Dissect` |
| The same for the canonical system of a class of infinite order, given one curve with a finite orbit | `canFind_closedDissection` | `Closed/Pieces/Main` |
| Lemma 8.14: at most three crossings | `HasPeriod.crossesAtMost_shortCurve`, `ptime_shortCurve` | `Closed/Periodic/FewCrossings` |
| Proposition 8.15: invariants on closed surfaces | `canFind_closedInvariants` | `Closed/Periodic/Main` |
| Fact 6.3(b): the canonical reduction system | `isReduction_crs`, `crs_eq_empty_iff` | `Pieces/Canonical` |
| Fact 6.4, for cyclic groups and without a metric | `nonempty_cellulation`, `nonempty_cover` | `Periodic/Realization`, `Closed/Realization/Main` |
| Fact 7.2: Nielsen's classification, in genus at least 2 | `exists_closedConjugates_iff_of_periodic` | `Closed/Periodic/Classification` |
| Section 2: tori and tubes, conjugate exactly when the graphs are isomorphic | `tori_and_tubes` | `Examples/Tubes` |
| Example 3.1 | `same_labelled_graph`, `two_gluings` | `Examples/TwoGluings` |

## Where Lean and paper differ

The formalization follows the outline of the paper. But topology enters only through the cyclic order at infinity, without metrics or measured laminations, so several steps are carried out differently. At those steps the Lean checks the result, and not the proof given in the paper.

- **Closed surfaces.** Lemmas 8.3, 8.4 and 8.5(c), and everything from Lemma 8.6 to Fact 8.13, are replaced. One search finds both reducing curves and singular points, by following the median of three points at infinity. In Proposition 8.15 a walk along the lifted curves replaces the two loops.
- **Periodic pieces.** Instead of the rotation types of the points with short orbits, the invariants list, for each power of the class, the number of points about which it turns by the least positive angle that its order allows. Lemma 7.3 is proved directly, and Fact 7.2 is deduced from it. Lemma 7.4 counts centres of rotation by a Lefschetz formula.
- **From graphs.** The reduction uses a sphere for each row and column of the adjacency matrix and a tube for each entry. `tori_and_tubes` starts from surfaces that are already cut into tori, and we do not construct one for every graph.
- **The algorithms of the note on braids** follow closest returns of iterated arcs, as in the Lean files of that note.
- Several polynomial bounds on orders, periods and denominators are larger.

Three things are left out. Babai's bound, which `quasipolynomial` improves, is not stated separately. No standard generators are defined, so a word in generators other than Dehn twists is converted only when their coordinates are given. The remark on the closed torus is not stated.

To check these proofs, run `python3 check.py mapping-class-conjugacy-gi-equivalent` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
