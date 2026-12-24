# Inner product is hard for depth-two threshold circuits, in Lean

This project proves the results of the paper from end to end, in Lean 4.34.1 with Mathlib, and assumes nothing.

- A depth-two threshold circuit with arbitrary real weights needs 2<sup>Ω(*n*<sup>1/12</sup>)</sup> gates to compute inner product, even on 51% of the inputs.
- Outside characteristic 2, a matrix that agrees with the Walsh–Hadamard matrix on 51% of the entries has rank 2<sup>Ω(√*n*)</sup>.
- Inner product is outside PH<sup>cc</sup>. So ⊕P<sup>cc</sup> ⊄ PH<sup>cc</sup> and PH<sup>cc</sup> ≠ PSPACE<sup>cc</sup>.
- A crossing cannot be appreciably shortened, by an exact sum of real networks or an approximate sum of integer ones.

## What to read

Paths are relative to `ThresholdCircuits/`. To trust the results, read `Definitions.lean` and `Statements.lean`, about 300 lines together. Rank, the operator norm, polynomials and the geometry of the plane are Mathlib's. From the shared library they take finite probability, AND/OR circuits, polylogarithmic growth and the order to which a polynomial vanishes. `Sanity.lean` checks that the models are neither empty nor all-powerful, that they include the threshold circuits of the shared library, and that the hypotheses can be met.

To see the argument, read `Main.lean`, which puts it together in a page. Every other file opens with a comment on what it does.

| Paper | Statement | Proof in `Main.lean` |
|:-|:-|:-|
| Theorem 1.1 | `CircuitTradeoff`, `InnerProductIsHard` | `circuit_tradeoff`, `inner_product_is_hard` |
| Theorem 1.2 | `ExplicitRigidity` | `explicit_rigidity` |
| Corollary 1.3 | `Rigidity` | `rigidity` |
| Corollary 1.4 | `PreprocessingDoesNotHelp` | `preprocessing_does_not_help` |
| The separations after it | `CommunicationClassesDiffer` | `communication_classes_differ` |
| Theorem 4.1 | `Certificate` | `certificate` |
| Theorem 7.2 | `CrossingTheorem` | `crossing_theorem` |
| Its case of exact sums | `CrossingCannotBeShortened` | `crossing_cannot_be_shortened` |
| Theorem 10.1 | `ProbabilisticSignRank` | `probabilistic_sign_rank` |
| Theorem 11.6 | `CrossingIdentity` | `crossing_identity`, from `Identity.lean` |

The statements have the printed constants, and differ from the printed ones in four ways. The communication classes are defined by alternating quantifiers and by rectangles, and `HierarchyIsConstantDepth` says that PH<sup>cc</sup> is the paper's class of circuits. Negations in these circuits are free. The random matrix of Theorem 10.1 takes finitely many values, which loses nothing, since only its signs matter. The theorem on crossings allows real coefficients and a real θ, and for exact sums it allows real entries.

## The steps

| Folder | What it proves | In the paper |
|:-|:-|:-|
| `LowerBounds` | The three lower bounds, from the polynomial | Sections 9, 10 |
| `Polynomial` | The polynomial exists: `CrossingTheorem.polynomialExists` | Theorem 8.1 |
| `Identity` | The crossing identity | Theorem 11.6 |
| `Geometry` | `System.duality`, `IsObstruction.curvature`, and the dichotomy `Geometry.fourPoint` | Sections 11, 13, 15 |
| `Linear`, `Explicit` | Two grids turn a counterexample into reductions that shorten the plane | Sections 12, 14 |
| `Tower`, `Regions` | Rerouting divides a network into regions: `Reroutes.dividesIntoRegions` | Sections 15, 16 |
| `Shrink` | Regions become small enough to look up: `DividesIntoRegions.formulasShrink` | Sections 17, 18 |
| `Diagonal`, `Simulation` | A program computes its own value plus one half: `DividesIntoRegions.not_formulasShrink` | Section 19 |

The last four rows are links in a proof by contradiction: their hypotheses come from a counterexample to Theorem 7.2. The notions that these steps share are in `Reductions`, `Networks`, `Expansions` and `Formulas`.

## Where the proof differs

Part II, from the crossing to the lower bounds, is followed closely. Transference is proved from Minkowski's theorem, with the loss 4*m*⁴ in place of *m*<sup>3/2</sup>. Part (b) of Theorem 8.1 is proved for ranks bounded by a power of 2, which is all that is used. Odd characteristic is reached by a Frobenius lift, and integer weights by the method of Frank and Tardos.

For Theorem 7.2, the Lean keeps the ideas of Parts III and IV but takes a shorter route. So it certifies that theorem and the crossing identity, and not each printed lemma of those parts.

- All the duality theorems follow from a single Hahn–Banach theorem for games, and the dichotomy comes from angles between geodesics.
- Identities stay exact, and are reduced modulo 1 only at the end. A bad outcome is charged to a weight that makes its term tiny, so nothing is skipped, aborted or amplified.
- Cost is measured by arithmetic formulas, in which a sum over outcomes is cheap. Programs that call such formulas, run by a universal tiling, take the place of the Turing machine.

## Checking it

To check these proofs, run `python3 check.py inner-product-depth-two-threshold` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
