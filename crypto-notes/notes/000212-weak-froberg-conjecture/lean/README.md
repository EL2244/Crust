# Fröberg's series in Lean

This project proves the weak Fröberg conjecture for any forms over any field, that commuting matrices come arbitrarily close to Fröberg's series, and the Boolean bound for *m* forms of one degree *d* with *dm* ≥ *n*. It also proves the consequences for the degree of regularity and the XL matrix, and five of the paper's examples. Nothing is assumed. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What to read

[Definitions](Froberg/Definitions.lean) and [Statements](Froberg/Statements.lean) say what is proved, in about 220 lines. The project uses Lean 4.34.1, and these two files import only Mathlib, from which they take polynomials and their degrees, ideals, quotients, dimension, matrices and power series. Nothing else has to be trusted. The proofs also use a few lemmas of the shared library.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1: the weak Fröberg conjecture | `FrobergBound` | `MainTheorems` |
| Theorem 1.2: matrices approach the series | `MatricesApproachSeries` | `MainTheorems` |
| Theorem 1.3: the Boolean bound | `BooleanBound` | `CharacteristicTwo` |
| Corollary 4.1: the degree of regularity | `RegularityBound`, `BooleanRegularityBound` | `PolynomialSystems` |
| Corollary 4.3: the XL matrix | `XLBound` | `PolynomialSystems` |
| Section 4.3: the degree of regularity of an easy system | `EasySystem` | `PolynomialSystems` |
| Theorem 6.2: commuting tuples | `CommutingTupleBound` | `Quadrics` |
| Proposition 6.8: the derivative of a tuple, over an infinite field | `DerivativeOfTuple` | `Quadrics` |
| The conclusions of the examples of Sections 1 and 4.1, and Example 7.4 in degree 10 | `TwentyQuadrics`, `FiveCubes`, `TwoHundredEquations`, `OneQuadric` | `Examples` |

The theorem that proves `FrobergBound` is `froberg_bound`, and so on. [Sanity](Froberg/Sanity.lean) tests the definitions. It shows, for instance, that the two rings have the familiar Hilbert series, that Theorem 1.1 and Corollary 4.3 bound the number of columns of a Macaulay matrix minus its rank, that powers of the variables attain both bounds, and that two matrices which do not commute can leave less than predicted. Theorem 1.2 takes the infimum in each degree separately, and `one_tuple_approaches_series` shows that one tuple comes close in any finitely many degrees at once.

## Following the proofs

[Main](Froberg/Main.lean) is a guide to the files. As in the paper there are two independent arguments.

**The best system and its derivative** (Sections 5 to 7). Start with `Elementary/Comparison`, where `ratios_never_drop` is the argument of the front page. `Quadrics` constructs the derivative, and `SquareRoots` deduces Theorem 1.1 for *n* quadrics and any further forms (`froberg_bound_of_quadrics`). `CharacteristicTwo` uses the same comparison for Theorem 1.3.

**A defect that shrinks** (Sections 8 to 10). The proof of `froberg_bound` itself uses only this longer argument. Read `Dual/Subspaces` for the conventions, and then `GrowthOfQuotients/AdmissibleModules`, `TwoConstructions` and `Induction`.

| Paper | Lean |
|:-|:-|
| Lemmas 5.1, 5.2, 5.3(b, c) and 5.4 | `eventually_cokerDim_le`, `exists_coordinates`, `exists_remainder`, `exists_combination`, `comparison` |
| Lemma 6.3 and Corollary 6.4 | `eventually_pencil_le`, `exists_close_to_best` |
| Lemmas 6.5 to 6.7 | `IsModuleModSquares.derived`, `IsModuleModSquares.derived_isSplit`, `IsModuleModSquares.hat`, `product_rule_coeff` |
| Lemmas 6.9 and 6.10 | `hasRoot`, `deform_generates` |
| Propositions 7.1 and 7.2, and Lemma 7.3 | `exists_stepDown`, `exists_stepUp`, `exists_expansion`, `isAlternating` |
| Theorem 8.1 and Proposition 8.2 | `noncommutative_rank`, `power_of_matrix` |
| Lemmas 8.4 and 8.5, and Corollary 8.6 | `hInf_le_forms`, `hInf_le_beta`, `eventually_defectLE`, `minimizing_module`, `beta_lipschitz`, `one_more_power` |
| Propositions 9.2 to 9.4 | `module_to_map`, `map_to_module`, `induction_on_degree` |
| Lemma 10.1(b) | `nearly_worst_sup` |

## Differences from the paper

- Some statements are more general. Theorem 1.2 holds over every infinite field, Theorem 1.3 allows *n* = 0, and the first part of Corollary 4.1 does not ask for *m* ≥ *n*.
- The degree of regularity of a Boolean system is that of the system with its field equations appended. For multilinear equations this is the paper's definition (`degreeOfRegularity_boolean`). The equations are not reduced first, so one like *x*₁² + *x*₂, which is linear after reduction, counts as a quadratic equation whose top part is zero in *R*<sub>*n*</sub>.
- Lemma 5.4 is stated for any averaging operator, and the infimum is taken there, once. Propositions 7.1 and 7.2 are therefore about single tuples.
- Lemma 6.5 is replaced by the two consequences that are used, and Lemma 7.3 is proved in the two degrees that are used.
- Sections 8 to 10 are transposed, so that maps lower the degree and quotients become subspaces. Theorem 8.1, and with it Proposition 8.2, Lemma 8.5 and Proposition 9.2, hold up to an arbitrarily small error, which disappears in the infima. In exchange, linear algebra and finite differences replace the division ring of the appendix, Grassmannians, SL₂, and the derivative of β in Lemma 10.1(a). Lemma 8.5 is stated for a single growth factor, with only the divided powers allowed to vary; the source of an admissible map is free over *S*[*y*<sub>*i*</sub>] for one given *i*.

Not formalized are Remark 4.2 (a direct proof of a weaker bound), the table of Example 7.4 outside degree 10 and the numbers of Sections 2 and 3 (which [code](../code) recomputes), and the background that the paper cites, which these proofs do not need: the known cases of equality beyond *m* ≤ *n*, the minimality of generic forms, matrix roots of forms of degree above two, and the asymptotic expansion of the degree of regularity.

To check these proofs, run `python3 check.py weak-froberg-conjecture` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
