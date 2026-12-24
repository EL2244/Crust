# Lück approximation fails in positive characteristic: the Lean proofs

The theorem, both corollaries, the answer to Abért's question, the numbered steps and the numbers of the front page are
proved, in Lean 4.34.1 with Mathlib. Nothing is assumed, and nothing is taken from another paper: Proposition 5.1 is
proved here by the printed argument.

## What to read

`Lueck/Statements.lean` has the results, in the terms of Mathlib and of four short files. To trust the main theorem, read
its statement and `Definitions/Approximation.lean` (normalized nullity, residual chain). The corollaries add
`Definitions/Covers.lean` and `Definitions/Graphs.lean`. The statements about the explicit matrix add
`Definitions/Construction.lean`. The library `shared` is used only in proofs.

For the proof, start with `Theorem.lean`, which puts the three chains together. The main idea is in the folder
`ManySolutions`: `Series` expands one sheet of the surface, `Root` shows that a Frobenius root lowers the degree, and
`Extension` joins the two. `Main.lean` and `Example.lean` prove each statement under its name in lower case, such as
`main_theorem : MainTheorem`.

| Paper | Statement | Proof |
|-|-|-|
| Theorem 1.2 | `MainTheorem`; over F, with the matrix and chains named, `ExplicitChains` | `Theorem` |
| Conjecture 1.1(b) and integrality fail | `ConjectureFails` | `Main` |
| Section 1, on cofinal chains | `LimitsAlongPChains`, `CofinalChains` | `Nullity/Monotone`, `Nullity/Cofinal` |
| Section 3, the parameters and groups | `SettingsExist`, `GroupStructure` | `Theorem`, `Groups/` |
| Lemma 3.1 | `SolutionsAreKernel` | `Matrix` |
| Lemma 3.2 | `Monotonicity`; as printed, `Setting.ν_antitone` | `Nullity/Monotone`, `Theorem` |
| Proposition 4.1 | `FewSolutions` | `FewSolutions` |
| Proposition 5.1 | `ManySolutions` | `ManySolutions` |
| Lemma 5.2, for a finite product | `Step.follows_rows`, `Step.follows_columns` | `ManySolutions/Series` |
| Corollary 6.1 | `BettiGrowthDependsOnChain` | `Betti` |
| Corollary 6.2 | `RankIsNotLocal` | `Graphs` |
| Section 6: Abért's question, for every p | `RankNeedNotConverge` | `Graphs/Weighted`, `Main` |
| Section 6: part (a) fails for sofic approximations | `SoficLimitNeedNotExist` | `Main` |
| Section 2: 17², at most 1024, at least 6400 solutions | `GridExample`, `RingExample`, `SurfaceExample` | `Example/` |
| (2.1) and (2.2) are unramified covers of the plane | `SurfaceCoversPlane`, `LangSurfacesCoverPlane` | `Example/Etale`, `Example/LangCover` |
| The lines on the surfaces (2.1) and (2.2) | `SurfaceSplits`, `LangSurfacesSplit` | `Example/`, `Background/Lang` |
| Every congruence cover lies on a surface (2.2) | `TowerLiesOnSurfaces` | `Example/Tower` |

The folder `Topology` proves the textbook facts behind Corollary 6.1: the singular homology of a polyhedron and of its
covers is simplicial homology, and its fundamental group is the edge-path group.

`Sanity.lean` relates the nullity to the usual form of the conjecture, which is stated with the image of the matrix over the group algebra k[Γ/N]. The nullity is the dimension of the kernel on columns (`nullity_eq_mulVec`), and it complements the rank on rows (`rank_vecMul_add_nullity`). The file also tests the definitions on small cases. `Sanity/Covers.lean` shows
that the number of sheets of a cover is the index of its subgroup, and that, over a locally path-connected base such as
a finite complex, the subgroup determines the cover up to homeomorphism.

## Where the Lean and the paper differ

- **The group G** is defined as the free product, and then shown to embed in SL₂(F[z]).
- **Lemma 3.2** is proved for every group and every matrix.
- **Lemma 5.2** stops the product W after k factors, so there are polynomials in place of power series, and the
  claims for a row hold modulo x^P and those for a column modulo y^P, where P = q^k. It is proved for matrices of any
  size.
- **Corollary 6.1** is proved with a simplicial complex in Euclidean space, much larger than the paper's cell complex. The matrix is first split into three-term equations. Each unknown then becomes a 2-sphere, and each
  equation a 3-sphere with three holes. Extra edges and triangles correct the fundamental group.
- **Corollary 6.2.** Having the same Benjamini–Schramm limit means that the frequency of every rooted ball has the same
  limit. For Abért's question the integers on the edges are bounded, and an isomorphism of balls keeps them.
- **The geometry of Section 2** explains the proof, which does not use it. Unramified cover means finite étale algebra
  over K[x, y], and for (2.1) the algebra is shown to be a domain, so that the plane is not simply connected. Not
  formalized are the reading of the root as a Frobenius splitting of regular functions, the remarks on ring covers that
  lie on surfaces and on leaving out the exponent 8, and the remark of Section 4 that G/Kⱼ is dihedral for p = 2.
- **The results of others** that Sections 1 and 6 recall are not formalized, apart from Lemma 3.2 and the remark on cofinal chains. None is used. The
  paragraph on sofic entropy in Section 6 rests on one of them, and is not formalized either.

To check these proofs, run `python3 check.py lueck-approximation-fails` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
