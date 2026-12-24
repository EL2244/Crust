# Lovász–Schrijver proofs need exponential length, in Lean

Both theorems of the paper are proved, with no hypothesis left open. That includes the expanders, and the Turing machines that print the formulas and compute the hard function in polynomial time. The project uses Lean 4.34.1 and Mathlib.

| Paper | Statement | It says |
|-|-|-|
| Theorem 1.1 | `ExponentialLength` | Explicit unsatisfiable CNFs of constant width, with O(n) variables and clauses, need more than 2ⁿ lines in LS, LS₊ and LS_bc. |
| Its formulas | `LiftedTseitinIsHard` | So does the lifted Tseitin formula of every large graph with n edges, degree d and expansion h, if the addresses have at least 6·10¹⁵ d/h bits. |
| Remark in Section 3.2 | `ManyLinearLines` | If only the linear lines of LS₊ are counted, it needs more than 2ⁿ/O(n) of them. |
| Remark after Theorem 1.1 | `ExponentialLengthSuffices` | 2^O(n) lines always suffice. |
| Proposition 8.1 | `StrongerRulesGiveShortProofs` | O(n²) lines suffice if lines of constant degree may be rounded, multiplied or concluded by branching. |
| Theorem 1.2 | `ExponentialCircuitSize` | A monotone function in P needs monotone linear programming circuits of size 2^Ω(m). |
| Theorem 7.2 | `UnsolvabilityIsHard` | Unsolvability of vertex equations needs size more than 2ⁿ, on every such expander. |

## What to read

To trust the result, read `LovaszSchrijver/Statements.lean` and the three files in `Definitions/`, about 350 lines. Beyond Mathlib, they use the shared library's CNFs, derivations, LS and LS₊, degrees of functions, multigraphs and their expansion, and polynomial time. The last is proved there to agree with Mathlib's (`polyTime_iff_tm2`).

The definitions are tested.

- **Formulas.** The hypotheses on the graph can be met (`exists_setting_margulis`), and the one on addresses follows from (3.1) (`Setting.of_blocks`). The lifted formula says that the hidden bits satisfy the Tseitin formula (`holds_liftedTseitin`).
- **Proofs.** LS_bc is sound, even with the stronger rules, and it imitates LS₊ and semantic cutting planes line for line (`Proofs/Simulations`). It derives a split cut in three lines (`Proofs/SplitCuts`). All three systems are complete (`Proofs/Model`). One family is both hard for them and easy with a stronger rule (`hard_and_easy`). The linear lines of a refutation in LS₊ form a refutation in the sense of `ManyLinearLines` (`Proofs/LinearLines`).
- **Circuits.** Every nondecreasing function of two real numbers is a gate, one linear program multiplies two nonnegative inputs, and the functions that have circuits are exactly the monotone ones (`Circuits/Model`). Circuits of AND and OR gates are imitated gate for gate, so Theorem 1.2 holds for them, and one linear program of size O(n²) recognizes bipartite perfect matching (`Circuits/Small`). If input wires are not counted, the least size changes at most quadratically (`Circuits/Wires`).

## The proof

Start with `Induction/LocallyTrue`, which is the induction, and `Safe/DimensionCount`, which is why the coefficients do not matter.

| Paper | Lean | File |
|-|-|-|
| Theorem 3.5 | `node_holds_somewhere` | `NodeTheorem`, `Induction/Submatrix` |
| From lines and gates to nodes | `SplitsVariables.refutation`, `Circuit.toNodes` | `Proofs/ToNodes`, `Circuits/ToNodes` |
| Lemmas 4.2 and 4.3 | `smallSetsStaySmall_columns`, `HidesBit.expandsInJuntas` | `Cells/Gadget`, `Cells/Expansion` |
| Lemma 4.4 | `Arrays.moment_marked`, `Arrays.tame_marked` | `Cells/ThreeLines` |
| Lemma 4.6 | `exists_balancing_weight`, `FewSpikes.flat` | `Cells/Scaling` |
| Lemma 4.7 | `ExpandsInJuntas.relative_error` | `Cells/RelativeError` |
| Lemma 4.8 | `IsCellSystem.remove_once` | `Cells/Removal` |
| Lemma 5.1 | `exists_pseudoDensity` | `Safe/Tseitin` |
| Lemma 5.4 | `exists_correction`, `most_selectors_generic` | `Safe/DimensionCount`, `Safe/FakeAverage` |
| Lemma 5.5 | `corrected_eq_zero`, `IsCorrection.pE_le`, `IsCorrection.abs_pE_le` | `Safe/FakeAverage`, `Safe/Correction` |
| Lemma 5.6 | `exists_geometricMean` | `Safe/Correction` |
| Lemma 6.2 | `most_frames_good`, `most_frames_goodRows` | `Induction/RandomFrames` |
| Lemma 6.3 | `GoodFrame.square_nonneg` | `Induction/GoodFrames` |
| Lemma 6.5 | `goodFrame_of_goodCells`, `GoodFrame.goodColumns` | `Induction/GoodCells`, `Induction/GoodFrames` |
| Lemma 6.6 and the induction | `locallyTrue_of_not_hasWitness`, `not_hasWitness` | `Induction/LocallyTrue` |

## Where Lean and the paper differ

The proof takes the steps of Sections 4 to 6, but with other estimates. So the lemmas of those sections have close counterparts here, and are not verified as printed, apart from Lemma 4.4 in the form of its first step.

- The inequality about three lines is used as a bound on a tail instead of a moment, and a function is flat if its large values contribute little to its mean.
- Lemma 4.2 has the exponent 1/2 in place of 0.9, and Lemma 4.3 bounds only the total error, as in (4.4). In Lemma 4.8 the subcube may depend on the element and not only on its cell. Lemma 5.1 is proved from the sets of vertices that the edges cut off, and Lemma 5.6 is stated as an inequality of arithmetic and geometric means.
- The Lean proof prepares more test functions than are needed, uses five scales instead of three, and prepares the rows separately for each selector.

Graphs may have loops. A graph is large if it has 10⁸ d/h vertices. The polynomial-time families of Theorems 1.1 and 1.2 have a member for every n and m. They are `liftedTseitin` and `unsolvable` on Margulis graphs, except that their variables are numbered and they read a loop twice instead of leaving it out. The short proofs are stated for `liftedTseitin` itself, not for that variant.

Theorem 3.5 has 4ⁿ in place of 2ⁿ, and Theorem 7.2 has 2ⁿ in place of 2ⁿ/4. Proposition 8.1 bounds the degree by four times the width, on the whole cube, and adds that each context fixes at most one variable. Remark 7.3 is not formalized.

To check these proofs, run `python3 check.py lovasz-schrijver-exponential-length` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
