# The smallest essential cover of the cube, in Lean

This project proves that, for n ≥ 1, the smallest essential cover of {0, 1}ⁿ has exactly ⌈n/2⌉ + 1 hyperplanes, over the reals and over every other field of characteristic zero. It uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. The theorems that the paper takes from the companion note are imported, with their proofs, from that note's project, `list-1-2-3-conjecture`. Tarsi's lemma, Saxton's theorem and a bound of Sauermann and Xu, which the paper recovers along the way, are proved here too. Hall's theorem and the Combinatorial Nullstellensatz come from Mathlib.

## What to read

To trust Theorem 1.1, read the first section of [Definitions](EssentialCovers/Definitions.lean), which has five short definitions, and `SmallestCover` in [Statements](EssentialCovers/Statements.lean). The rest of these two files, about 200 lines in all, covers the other results. Every notion that they do not define is Mathlib's, except that Tarsi's lemma takes clauses and their variables from our library (`Shared.ProofSystems.CNF` and `Shared.ProofSystems.Expansion`). Each statement `FooBar` is proved by the theorem `foo_bar` in [Main](EssentialCovers/Main.lean).

A hyperplane is given by an equation. As a test, the theorem is stated twice more: `SmallestArrangement` takes hyperplanes as Mathlib's affine subspaces of dimension n − 1, and `SmallestSystem` writes out the three conditions for a matrix of coefficients, with a vertex of its own for each equation.

[LowerBound](EssentialCovers/LowerBound.lean) shows the idea. In four lines it combines Lemma 2.1 ([CrowdedSet](EssentialCovers/CrowdedSet.lean)), the freezing of variables ([Freezing](EssentialCovers/Freezing.lean)) and the count of Figure 2 ([Staircase](EssentialCovers/Staircase.lean)).

| In the paper | In Lean | Proved in |
|-|-|-|
| Theorem 1.1 | `SmallestCover`, `SmallestArrangement`, `SmallestSystem` | Main, Arrangements |
| The construction is an essential cover | `PairingIsEssential` | UpperBound |
| Lemma 2.1 | `CoverHasCrowdedSet` | CrowdedSet |
| Figure 2 | `staircase` | Staircase |
| A cover with no redundancy is itself crowded | `IrredundantCoverIsCrowded` | LowerBound |
| Section 2: the bound of Sauermann and Xu, and a cover that meets their condition | `NondegenerateCover`, `layers_nondegenerate` | LowerBound, WhyTwo/Layers |
| Section 3: the same argument for clauses | `Tarsi`, `tarsi_sharp` | WhyTwo/Clauses |
| Section 3.1: a surviving term leaves a vertex uncovered | `CoverIffProductVanishes`, `SurvivingTermSuffices` | WhyTwo/Terms |
| Section 3.1: no negative coefficients | `NoCancellation`, `Saxton` | WhyTwo/Nonnegative, WhyTwo/Layers |
| Section 3.2: the coefficient is a permanent | `coeff_product` | WhyTwo/Terms |
| Section 3.2: writing every row twice, and the last unit | `exists_survives_of_two_each`, `TermSurvivesUnlessCrowded` | WhyTwo/Twice |
| Section 3.3: other fields | `CharacteristicZero`, `ModuloPrimes` | Main, WhyTwo/Layers |
| The covers that are not essential, and Figure 1 | `two_hyperplanes`, `three_hyperplanes`, `not_essential`, `pairing_three` | Examples |
| The cover of {0, 1}⁴ in Section 2 | `two_steps_essential`, `two_steps_crowded`, `two_steps_frozen`, `two_steps_face` | Examples |
| The diagonals of the square | `product_diagonals`, `diagonals_cancel` | Examples |

## Where the proofs differ from the paper's

- The upper bound treats even and odd n together, by pairing a bit that is left over with the constant 0.
- Frozen variables stay in the cube, with the coefficient 0, so that nothing is renumbered.
- Lemma 2.1 is stated for a set of equations. When freezing makes two of them coincide, they count once.

As in the paper, Theorem 1.1 takes only the counting criterion from the companion note. The argument of Section 3.2 is carried out from the splitting theorem when every k equations involve 2k variables. For 2k − 1 variables, which the paper only sketches, we use Theorem 6.1 of the companion note.

## What is left out

The earlier lower bounds for essential covers, and the remark in Section 3.2 that the weaker lemma already gives n ≤ 2m − 1, are not stated separately. Theorem 1.1 implies these bounds.

To check these proofs, run `python3 check.py cube-essential-cover-size` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
