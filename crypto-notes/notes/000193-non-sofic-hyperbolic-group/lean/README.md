# A hyperbolic group that is neither residually finite nor sofic, in Lean

This project proves the results of the paper's introduction, for the paper's own group *E* and complex *X*. It uses Lean 4.34.1 and Mathlib, and assumes nothing. Theorem 1.1 reads:

```lean
structure IsCounterexample (Γ : Type) [Group Γ] (ζ : Γ) : Prop where
  hyperbolic : WordHyperbolic Γ
  central : ζ ∈ Subgroup.center Γ
  order_two : orderOf ζ = 2
  mem_of_finiteIndex : ∀ H : Subgroup Γ, H.FiniteIndex → ζ ∈ H
  not_sofic : ¬ Sofic Γ

def MainTheorem : Prop := ∃ (Γ : Type) (_ : Group Γ) (ζ : Γ), IsCounterexample Γ ζ
```

## What to read

[`Definitions`](HyperbolicNonsofic/Definitions.lean) has the notions that Mathlib lacks: hyperbolic and sofic groups, CAT(−1) spaces, and the links, covers and cochains of a simplicial complex. With the first part of [`Statements`](HyperbolicNonsofic/Statements.lean) it comes to about 170 lines, and beyond Mathlib that is all one must trust for the results of the introduction. The statements about the explicit examples also use [`Construction`](HyperbolicNonsofic/Construction.lean), which takes from the library `shared` only the `Fintype` and `DecidableEq` instances of Mathlib's `GaloisField`.

[`Main`](HyperbolicNonsofic/Main.lean) assembles the main theorems. The last column of the table names the modules that hold each argument. A module's lemmas are in the folder of the same name.

| Paper | Theorem | The argument |
|:-|:-|:-|
| Theorem 1.1; the same for *E*, with any choice of *I* and *T* | `main_theorem`; `the_group`, `choices_exist` | `Complex`, `CentralExtension`, `SoficApproximations` |
| The group is finitely presented, not residually finite, and not virtually torsion-free; the same for *E* | `neither_residually_finite_nor_sofic`; `the_group_is_not_residually_finite` | `Main` |
| An infinite hyperbolic group with no nontrivial finite quotient | `no_finite_quotients`, `exists_no_finite_quotients`† | `NoFiniteQuotients` |
| Theorem 1.2; the same for *X*, with its 2¹¹² triangles; there the ninth cannot be an eighth | `covers_theorem`; `the_complex`; `nearly_sharp` | `Metric`, `TrueCovers` |
| Lemma 3.1, the vertex groups | `mem_vertexGroup`†, `edgeGroups_generate`† | `Complex` |
| Section 3.2: edges and triangles are determined by their vertices | `edge_eq_edge_iff_ends`†, `triangle_injective`† | `Complex` |
| Lemma 3.3, the girths of the links; they are exactly 8, 6 and 6 | `link_girths`; `egirth_link`† | `Complex`, `Tests/Girths` |
| Proposition 3.4: the piecewise hyperbolic metric gives *X* its topology and is locally CAT(−1) | `glued_metric_X`† | `Metric` |
| Proposition 3.4: the universal cover is contractible, and Λ = π₁(*X*) is torsion-free and hyperbolic | `aspherical`, `fundamental_group` | `Curvature`, `Hyperbolicity`, `Topology` |
| Section 4: *E*/⟨ζ⟩ = Λ, and the lamps go out on the universal cover | `extension`, `lamps_go_out_at_infinity` | `CentralExtension`, `Curvature` |
| Proposition 4.2 | `E.orderOf_ζ`†, `E.wordHyperbolic`† | `CentralExtension` |
| Lemma 5.1 and Proposition 5.2, the code at a vertex | `dual_RS`†, `finrank_localCode`† | `VertexCount` |
| Theorem 6.1, the count on a cover | `dimension_count` | `CoverCount` |
| Lemmas 6.2 and 6.3: the code is large | `dim_pairs`†, `euler_inequality`†, `code_is_large`† | `CoverCount` |
| Lemmas 6.4 and 6.5: if the lamps go out, it is small | `eq_zero_of_vanishes_on_lit`†, `code_is_small`† | `CoverCount` |
| Proposition 7.1 | `approximate_actions` | `SoficApproximations` |

† Stated beside its proof, not in `Statements`.

The last part of `Statements` tests the definitions against known facts, which are proved in the folder `Tests`. Hyperbolicity agrees with slim triangles, does not depend on the generators, and holds for free groups of finite rank but not for ℤ². Soficity is equivalent to embedding in a metric ultraproduct of symmetric groups, which is the definition in Pestov's survey, and it is enough that nontrivial elements move some fraction of the points. Residually finite and amenable groups are sofic, among them ℚ/ℤ, which is not residually finite (`sofic_not_residuallyFinite`†). Comparison triangles exist, the hyperbolic plane is CAT(−1), and the Euclidean plane is not. The covers in Theorem 1.2 are simplicial, and every covering space with finitely many sheets is one of them. A coboundary fails the condition on the cochain (`coboundary_not_far`†), and the sphere with one lamp lit meets every clause of Theorem 1.2 but the one on curvature (`sphere_example`†). That it fails this clause follows from the Cartan–Hadamard theorem, which is not formalized. What is proved is that the sphere keeps a lamp on in every cover, finite or not (`sphere_keeps_its_light`†), while *X* does not; for *X*, asphericity and hyperbolicity are proved apart from the metric.

## What is left out

- Like Theorem 1.2, `Statements` says that *X* has *some* locally CAT(−1) metric. Proposition 3.4 means the piecewise hyperbolic one. It is defined in `Metric/Realization` and the files that it imports, which one must read to trust `glued_metric_X`.
- The computations over small fields and the comparisons with surfaces and polygons (Section 2), Remark 3.2, the description of Λ by a triangle of groups (Section 3.3), the map to the octahedron (Section 4) and the remarks of Section 9 are not formalized.

## Where the proof differs

The algebra of Section 3 and all of Sections 5 to 7 follow the paper, with its constants. The basic facts about linear codes, including Lemma 5.1, come from `shared`. Types are numbered from 0, and permutations compose from right to left.

The paper quotes its geometry from Bridson and Haefliger, and here each quoted theorem is proved or replaced. `Metric` proves, for these triangles, that the link condition implies local CAT(−1) (`NegativelyCurved.locallyCATMinusOne`†), and `Hyperbolicity` proves the consequence of the Švarc–Milnor lemma that the paper uses: a group that acts properly and cocompactly on a locally finite hyperbolic graph is hyperbolic (`wordHyperbolic_of_action`†). `Curvature` replaces the Cartan–Hadamard theorem by combinatorics. Since the links have girth at least 6, edge paths can be straightened by local moves in any order, with the same result. The straight paths to a base point form a tree, along which the universal cover contracts and its lamps can be put out, so ζ ≠ 1. Since one type of link has girth at least 8, spheres shrink quickly towards the base point, so the cover is hyperbolic.

For the group with no finite quotients, the paper cites Kapovich and Wise and Ol'shanskii. `NoFiniteQuotients` has a self-contained proof of that step, which amalgamates two free products of copies of *E* along words that hardly overlap.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py non-sofic-hyperbolic-group` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
