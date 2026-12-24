# The diameter bound in Lean

This folder proves the main theorem of the paper, starting from the definition of a polyhedron.

> There is a constant *C* such that Δ(*d*, *n*) ≤ (2*n*)<sup>*C*√(log 2*d*)</sup> for all *n* ≥ *d* ≥ 1. Moreover, Δ(*d*, *n*) ≤ *n*<sup>(10√6 + o(1))√(log *d*)</sup> as *d* → ∞, uniformly in *n* ≥ *d*.

Every theorem, proposition, lemma and corollary of the paper is proved, and nothing is assumed. The facts about polyhedra that the paper takes from the textbooks are proved as well, in the form that the proof needs: one inequality for each facet suffices, and any two vertices of a face are joined by a walk within that face.

## What to read

For the main theorem, read [`Definitions/Polyhedra.lean`](PolyhedronDiameter/Definitions/Polyhedra.lean), which is one page, and the first three statements in [`Statements.lean`](PolyhedronDiameter/Statements.lean). A polyhedron is a set of points, and its dimension, facets, vertices and edges are defined from that set alone. It may be unbounded or degenerate, and need not be full-dimensional. Faces and vertices are Mathlib's exposed sets and exposed points, and the diameter of a graph is Mathlib's `SimpleGraph.ediam`. The other statements need the other two files in `Definitions`. The four files together have about 230 lines, and rest on Mathlib alone.

| Paper | Lean theorem |
|-|-|
| The first sentence of the abstract | `short_paths` |
| Theorem 1.1 | `diameter_bound`, `asymptotic_diameter_bound` |
| The same two bounds for *F* | `length_bound`, `asymptotic_length_bound`; `F_le_rpow` has *C* = 2010 |
| *F* is a maximum | `largest_length` |
| Proposition 2.5 | `long_minor` |
| Theorem 2.6 | `recursion` |
| Corollary 9.1 | `iterated_bound`, `logarithmic_bound` |
| Lemma 9.2 | `polyhedron_bound` |
| Corollary 9.3, and normal complexes | `connected_layer_family_bound`, `set_graph_bound`, `normal_complex_bound` |

The folder `Examples` tests the definitions. Vertices are the same as extreme points, *n* inequalities give at most *n* facets, and the cube has exactly 2*d* facets and gives Δ(*d*, 2*d*) ≥ *d*. The theorem `linear_program_paths` restates the first bound for the region *Ax* ≤ *b* of a linear program, with *C* = 2010 and with none of our definitions. The usual definition of a normal complex, that every link has a connected dual graph, implies ours (`isNormal_of_links`). A connected dual graph alone is not enough (`pinched_not_normal`). The folder also has the halving argument of Kalai and Kleitman, Example 2.4, a normal complex, a connected layer family and a sequence that fails to be one.

The constant 2010 is coarse. With it, the first bound drops below *n*<sup>log *d* + 2</sup> only when log *d* exceeds four million. In the thousands, Corollary 9.1(a) does better. At log *d* = 4000 it gives Δ(*d*, 2*d*) < *d*<sup>1950</sup> (`below_halving`), whereas the recursion of Kalai and Kleitman, no matter how well it is solved, gives no bound below *d*<sup>1985</sup> (`le_of_halving_recursion`).

## The proof

It follows the paper and uses the parameters given there. The lemmas of Sections 2 and 6 to 8 are stated beside their proofs, with the definitions that only they need.

| File | Paper | Main lemmas |
|-|-|-|
| `Minors` | Lemma 2.3 | `IsMinor.isConvex`, `unionOf_subset`, `trans`, `isLayerSystem`; `IsConvex.between_windows` |
| `PartitionFunction` and its folder | Lemmas 6.1 to 6.4 | `Φ_nonneg`, `Φ_le_sum`, `Φ_mono`, `Φ_mono_weight`, `Φ_add_le`, `exists_small_link`, `le_Φ_inter`, `mean_size_le`, `Z_le_of_rank` |
| `Containers` | Lemma 7.2 | `container_full`, `exists_fingerprint`, `exists_dense` |
| `Dichotomy` | Lemma 7.3 | `exists_colors`, `share_or_split` |
| `Rounds` and its folder | Lemmas 8.2 and 8.3 | `AfterSteps.step`, `exists_splitting_windows`, `one_round`, `many_rounds` |
| `LongMinor` | Section 8.2 | `admissible`, `cost_le`, `long_minor` |
| `LargestLength`, `Recursion` | Theorem 2.6, Section 9.1 | `recursion` and the bounds on *F* |
| `DistanceLayers`, `Polyhedra` and its folder, `Abstractions` | Sections 9.2 and 9.3 | `IsLabeling.ediam_lt`, `exists_walk`, `exists_inequalities` |
| `Main` | Theorem 1.1 | |

Lemma 9.2 and Corollary 9.3(b) are derived from one lemma about graphs whose vertices carry complexes, and they do not need *n* ≥ *d* ≥ 1. Lemma 6.2 is derived from Mathlib's four functions theorem, of which the paper's Harris–Kleitman inequality is a special case. Lemmas 8.2 and 8.3 are proved for any parameters that leave room for enough steps, and `admissible` says that those of (8.1) do.

Some side remarks are not formalized: the known fact that simplicial spheres are normal (Section 9.3), the two crossing points in Section 9.1, and the informal Sections 3 to 5.

To check these proofs, run `python3 check.py polyhedron-diameter-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
