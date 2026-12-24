# The Lean proofs

This project proves the additive basis conjecture, and every other numbered result of the paper. The main statement is

```lean
def UnionOfBases : Prop :=
  ∀ q n : ℕ, IsPrimePow q → BasesSuffice (ZMod q) n (2 * (q - 1))
```

**Nothing is assumed.** Olson's lemma, the lemma of Nagy, Pach and Tomon on bases over F<sub>q</sub> and the step from additive bases to zero-sum cycles are proved here, and the structure theorem for finite abelian groups and the Combinatorial Nullstellensatz come from Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To see what is proved, read [Definitions.lean](AdditiveBases/Definitions.lean) and [Statements.lean](AdditiveBases/Statements.lean), about 200 lines in all. They import only Mathlib.

To see why it is true, read [Levels.lean](AdditiveBases/Levels.lean), where the vectors climb, and then [Conjecture.lean](AdditiveBases/Conjecture.lean). They follow Sections 4 and 5 step by step.

| Paper | Statement | Proved in |
|-|-|-|
| The conjecture and Theorem 1.1 | `AdditiveBasisConjecture`, `UnionOfBases` | Conjecture |
| Introduction: equal bases, other finite fields | `EqualBases`, `FailsOverOtherFields` | Limits |
| Introduction: the conjecture of Nagy, Pach and Tomon | `BasesOverFiniteFields` | Consequences/FiniteFields |
| Introduction: orientations of graphs | `Orientations` | Consequences/Orientations |
| Section 3: p ≤ c(p) ≤ 2(p − 1), the modulus 6 | `LowerBound`, `LeastConstant`, `OlsonFailsModuloSix` | Limits |
| Theorem 5.1 | `UnionOfGeneratingSets` | Conjecture |
| The definition of d(K) | `DavenportWellDefined` | Conjecture/Olson |
| Theorem 5.2 | `CriterionBySubgroups` | Conjecture |
| Theorem 6.1, and its case of 2(q − 1) bases | `ProductsOfLinearForms`, `BasesContainFullProduct` | LinearForms |
| Corollary 7.1, and its sharpness | `SmallAdditiveBases`, `SmallAdditiveBasesSharp` | Consequences/SmallBases, Limits |
| Corollary 7.2 | `NonzeroPermanent` | Consequences/Permanents |
| Corollary 7.3, and the two cases after it | `CoefficientSets`, `BasesWithCoefficientSets`, `ThreeBasesNowhereZero` | Consequences/Coefficients |
| Section 7.4 | `ZeroSumCycles` | Consequences/Cycles |

The proof of `UnionOfBases` is called `union_of_bases`, and so on. Lemmas 4.1, 5.3 and 5.4, Proposition 5.5 and Lemma 6.2 are stated beside their proofs, as `choose_levels`, `olson`, `mul_ne_zero_of_supported`, `three_parts` and `subproductsSpan_of_full_length`.

[Sanity.lean](AdditiveBases/Sanity.lean) tests the definitions. Theorem 1.1 follows in a form that speaks only of integer matrices, determinants and congruences. The running example in Z<sub>3</sub><sup>2</sup> comes out as in the paper, and d(K) + 1 is Davenport's constant of the p-group K. The theorem on orientations applies to two vertices joined by 2(p − 1) parallel edges, a single edge misses a pair of out-degrees modulo 3, and some labeling of (q − 1)n vertices has no zero-sum cycle.

## Where Lean and the paper differ

- Theorem 6.1 uses the same levels and the same substitution z ↦ z + s, but no changes of variables. The induction shows that the subproducts span each quotient of the truncated algebra, and a product of full length is picked only at the end.
- For zero-sum cycles the paper cites Christoph, Knierim, Martinsson and Steiner, and states N = O(pn). Here the whole argument is given, through a version of Haxell's theorem for vector labels, and the bound is N ≤ 10pn.
- Where the introduction orients a graph with "enough" edge-disjoint spanning trees, the number here is 2(p − 1).

The informal account in Section 2, the remark on the weak 3-flow conjecture, the remark in Section 3 that p bases suffice in the plane, which rests on Peng's theorem, and the results cited for comparison are not formalized.

## Checking it

The project uses Lean 4.34.1 and Mathlib, and takes two lemmas on permanents from the shared library.

To check these proofs, run `python3 check.py additive-basis-conjecture-proof` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
