# A counterexample to Wall's D(2) problem, in Lean

This project proves the three theorems of the paper. They are stated for topological spaces, in terms of Mathlib's CW complexes, homotopy equivalences, fundamental groups, covering maps and singular homology. Nothing is assumed: where the proofs need algebraic topology that Mathlib lacks, it is proved here too.

## What to read

`RelationGap/Statements.lean` has the results, on one page. Besides Mathlib, it uses only the two files in `RelationGap/Definitions`. `Groups.lean` has the group *G* and the relation module, and `Topology.lean` has Wall's condition D(2). Mathlib has no cohomology with local coefficients, so H³(*X*; *M*) is defined there as in Section 3.H of Hatcher's *Algebraic Topology*, by equivariant cochains on the universal cover.

| In the paper | What it says | Lean |
|-|-|-|
| Theorem 1.1 | A 3-complex with twelve cells and fundamental group *G* satisfies D(2), and is not homotopy equivalent to any 2-complex, finite or infinite. | `d2_counterexample` |
| Theorem 1.2 | The relation module needs exactly four generators, and *R* exactly five normal generators. The deficiency of *G* is zero. | `gap_of_one`, `deficiency_zero` |
| Theorem 1.3 | No almost acyclic 2-complex has fundamental group *G*. | `obstruction` |
| The table in Section 1 | Any two of the three wishes can be granted, but not all three. | `three_wishes` |
| Section 2.1, Proposition 3.3 | *R* = *N*[*R*,*R*], and yet *a*² is not in *N*. | `circular_proof` |
| Proposition 5.1 | Howie's theorem on elements of order two. | `howies_tower` |
| Proposition 6.5, Section 2.3 | Finitely generated perfect subgroups of *G* are trivial, and yet [*G*,*G*] is perfect. | `perfect_subgroups` |
| From Lemmas 3.2 and 6.1 and Proposition 6.2 | *G* is infinite and virtually free, and *a* has order two. ⟨*a*,*b*⟩ ≅ S₃ and ⟨*u*,*v*⟩ ≅ SL₂(𝔽₃). The abelianization is ℤ. | `shape_of_G`, `vertex_groups`, `abelianization_of_G` |
| Remark 7.1 | Three generators suffice for a gap. | `gap_with_three_generators` |

The folder `Examples` tests the definitions.

- Each half of D(2) fails for the 3-sphere and holds for every connected 2-complex (`three_sphere_fails`, `two_complex_satisfiesD2`).
- The coefficients in D(2) are modules over the deck group, which is the fundamental group (`deck_eq_fundamentalGroup`).
- The action on the coefficients matters. There is a finite 3-complex with fundamental group ℤ that meets the first half of D(2), and the second half for every module with the trivial action, but fails D(2) (`twisted_coefficients_matter`). The proof attaches a 3-cell to S¹ ∨ S² along 2 − *t*.
- If the universal cover is acyclic, then H³(*X*; *M*) vanishes just when Mathlib's group cohomology H³(π₁*X*; *M*) does (`h3Vanishes_iff_groupCohomology`). Some complex whose group is free of rank two has such a cover (`exists_acyclic_cover`), and the proof uses a wedge of two circles.
- The hypotheses of Proposition 5.1 can be met (`poincare_spine`).

**Not formalized** are the two results that close Section 7: Proposition 7.2, on the wedge *X* ∨ S², and Corollary 7.3, on the realization problem. Side remarks, such as that *X* is a plus construction and that *F*/*N* is torsion-free, are not formalized either, and the same holds for the steps that the routes below avoid. These include the descriptions of *G* as an HNN extension and of [*G*,*G*] as an amalgam, and most of Lemmas 6.3 and 6.4.

## The proofs

Start from `Theorems.lean`, which is Section 7. Each of the four files in this list has a folder of the same name with its steps.

- **`RelationModule.lean`** is Section 3, as printed.
- **`Complex.lean`** is Section 4. The sphere σ is obtained from homotopies, as in Section 2.1, while Section 4 uses the Hurewicz theorem. The central step, `hidden_commutator`, is in `Complex/Derivations.lean`. Lemma 4.1 becomes the statement that every cover of *X* has the same homology as its part over *L*.
- **`Tower.lean`** is Section 5. The tower and Lemma 5.2 are about a presentation, not a triangulation, and the tower separates 2-cells, not vertices. So Theorem 1.2, in `Gap.lean`, uses no topology.
- **`Group.lean`** is Section 6, by a shorter route. The line of finite groups becomes a tape on which *G* acts, with a matrix of SL₂(𝔽₃) in each cell. A subgroup that fixes a tape is free. Peeling the cells from the left shows that a finitely generated perfect subgroup fixes every tape.

`Background` has the textbook material that Mathlib lacks: the attaching of cells; subdivision, excision and the relative homology of attached cells; a criterion for H³ to vanish with local coefficients; van Kampen's theorem for cells; the universal cover of a CW complex; and H₁ as the abelianization of π₁. To compute with Mathlib's singular chains, it writes them as finite sums of simplices (`Homology/FormalSums.lean`). Wreath products and a few lemmas on free groups come from the repository's [shared library](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared).

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py wall-d2-counterexample` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
