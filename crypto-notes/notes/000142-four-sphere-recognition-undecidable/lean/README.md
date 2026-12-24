# No algorithm recognizes the 4-sphere, in Lean

This project proves all the theorems and corollaries of the paper, with no hypotheses. It uses Lean 4.34.1 and Mathlib. The topology that Mathlib lacks is proved here, and the theorem of Novikov and Boone is proved in the shared library. The headline says that the boundary of the 5-simplex is `Unrecognizable`:

```lean
def Unrecognizable (N : Set (ℕ → ℝ)) : Prop :=
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | PLHomeomorphic M.1.space N} ∧
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | Nonempty (M.1.space ≃ₜ N)} ∧
  ¬DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 | Nonempty (M.1.space ≃ₕ N)}
```

An algorithm is a partial recursive function. Its input is promised to be a manifold or a knot, and on other inputs it need not halt.

## What to read

To trust the results, read [Statements](FourSphere/Statements.lean) and the four files of [Definitions](FourSphere/Definitions), which define PL maps, complexes, smoothings and 2-knots. They come to about 340 lines. Computability, fundamental groups, homotopy equivalence, simplicial homology and topological and smooth manifolds are Mathlib's. Two short definitions, `ComputableFrom` and `wordProblem`, come from the shared library. [Sanity](FourSphere/Sanity.lean) tests the definitions on examples and counterexamples. PL manifolds are defined by charts, and `isPLManifold_iff_links` proves that they are the complexes whose vertex links are PL spheres.

| Paper | Lean, in [Main](FourSphere/Main.lean) |
|-|-|
| The title | `sphere_unrecognizable`, `round_sphere_unrecognizable` |
| Theorem 1.1 | `sphere_reduction` |
| Corollary 1.2 | `no_manifold_recognizable`, `no_smooth_manifold_recognizable`, `no_manifold_recognizable_in_any_sense` |
| Theorem 1.3 | `unknot_reduction`, `unknot_unrecognizable`, `unknot_unrecognizable_in_any_sense` |
| Theorem 1.4 | `knot_with_unsolvable_word_problem` |
| Corollary 7.3 | `no_computable_bound_on_moves` |
| Corollary 7.4 | `five_manifolds_unrecognizable`, and `five_manifolds_unrecognizable_in_any_sense` for manifolds with boundary |

**What "smooth" means here.** A triangulated manifold counts as diffeomorphic to a smooth manifold if it is so in some compatible smooth structure, in Whitehead's sense. The smoothing theory cited in the paper's introduction, by which there is exactly one such structure, is neither proved nor used. Nor is Whitehead's theorem that every smooth manifold can be triangulated: as in the paper, *N* comes with a triangulation, and we construct one for the round sphere. Knots are PL only. A knot is `IsUnknotted` if it is the boundary of a 3-dimensional cube in one PL chart of *S*⁴, and unknottedness is undecidable in every sense between this and having a commutative group. Bounding a locally flat PL ball, `BoundsBall`, is proved to be one such sense. Smooth unknotting is another by the cited theorem of Wall, which is not formalized.

**Bistellar moves.** Corollary 7.3 is proved as printed. Pachner's theorem, that some number of moves always suffices, is neither proved nor used.

## The proof

`Main` puts the theorems together from four steps, which its first comment lists. Each file begins with its idea.

| Paper | Lean | Where |
|-|-|-|
| Lemmas 3.1(d), 3.2, 3.3 | `infiniteOrder_letter`, `IsBlock.centralizes_of_commute`, `dials_mem` | `KnotGroup` |
| Lemma 4.1, Definition 4.2 | `starWord_mem_iff`, `KnotGroup` | `KnotGroup` |
| Proposition 4.3 | `main_proposition`, from `TrivialCase` (Section 5) and `NontrivialCase` (Section 6) | `KnotGroup` |
| The twist-spun trefoils | `isKnotGroup_block` | `TwistSpin` |
| Lemma 7.1, in the form used | `IsFramed.exists_cancelling_meridians`, `exists_detours` | `Surgery`, `Sliding` |
| Proposition 7.2, without the Gluck twist | `KnotGroup.dominoes`, `Dominoes.isKnotGroup`, `exists_twoKnot_knotGroup` | `KnotGroup`, `Constructions`, `Main` |
| Σ_w and K_w | `IsKnotGroup.exists_manifolds`, `IsKnotGroup.exists_knots` | `Constructions` |
| Section 7.3 | `exists_effective_doubleSurgery`, `exists_computable_triangulation`, `exists_computable_twoKnots` | `Surgery`, `Triangulation` |

The textbook material is in `Homotopy` (van Kampen), `Homology` (Euler characteristic and duality), `Groups` (Grushko), `Semilinear`, `Topology` and `Tubes`. The route differs from the paper's in four ways.

- **Everything is piecewise linear from the start,** with rational data. Fourier–Motzkin elimination decides first-order properties of such data, so the algorithms are exhaustive searches, and no comparison with smooth surgery is needed.
- **Framings are kept track of,** where the paper uses the theorems of Gluck and Gordon to ignore them. Each surgery circle is a framed meridian that has been sent on a detour. If the detour can be shrunk, a PL homeomorphism takes the circle back, with its framing.
- **The knots are built in ℝ⁴, one block at a time,** and *N* # Σ_w is built directly in a chart of *N*.
- **In the group theory,** an action of a triangle group replaces the Brieskorn manifolds, and the groups of Section 6 are built a little differently, from HNN extensions and a wreath product.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py four-sphere-recognition-undecidable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
