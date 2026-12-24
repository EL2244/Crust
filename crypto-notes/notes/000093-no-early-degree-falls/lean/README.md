# No early degree falls, in Lean

This project proves all five theorems of the paper, and the other results of its front page and introduction. That includes the threshold n²/(8M), the two finite sizes, and the bound of 2²¹⁴ for MinRank with any number of kernel vectors. It uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. The kernel checks all numerical conditions in exact arithmetic.

## What to read

To trust the results on random systems, read [Definitions](DegreeFalls/Definitions.lean) and [Statements](DegreeFalls/Statements.lean), about 240 lines in all. For MinRank, add [its definitions](DegreeFalls/MinRank/Definitions.lean) and [statements](DegreeFalls/MinRank/Statements.lean), about 140 lines. Beside Mathlib they use two notions of the shared library: `(unif Ω).pr E`, the probability of an event under the uniform law, and `HasDegreeLE`, the degree of a function. Each statement `FooBar` in the table is proved by the theorem `foo_bar`. The two `Sanity` files test the definitions: regularity is the condition in the usual definition of semi-regular sequences, falls do occur, the derivations include the refutations of the polynomial calculus, planted systems are covered, the ranges of the asymptotic theorems are not empty, the model for MinRank contains the guess of a kernel vector and Crossbred in its usual form, and the bound on the cost admits large matrices.

To see the idea, start from [Main](DegreeFalls/Main.lean). [Transfer](DegreeFalls/Transfer.lean) shows that one example is enough, and [Curve](DegreeFalls/Curve.lean) builds the examples, with the Horace method in [Interpolation](DegreeFalls/Curve/Interpolation.lean). The second half of the paper starts from [MinRank/Main](DegreeFalls/MinRank/Main.lean).

| In the paper | In Lean | Proved in |
|-|-|-|
| No degree fall much below n²/(8M); the bilinear counterpart | `NoEarlyDegreeFalls`, `NoEarlyBilinearFalls` | Main |
| Theorems 1.1 and 1.2 | `QuadraticThreshold`, `BilinearThreshold` | Thresholds |
| The series (1.1) counts monomials, and turns negative | `SeriesCountsMonomials`, `RegularityBreaksDown` | Thresholds/Series |
| The degree that the series predicts | `PredictedDegree` | Thresholds |
| The degrees 40 and 48, 11 and 17 | `FiniteSizes` | Thresholds/Finite |
| M = n; dropping equations | `LinearlyManyEquations`, `RegularUpTo.sublist` | Main, Thresholds/Examples |
| Theorem 2.1, Lemma 5.2 | `OneExampleIsEnough`, `IsCutOut.pr_not_liesIn_le` | Transfer, Transfer/RandomVector |
| (Concatenation), (Rank), (Extension) | `regular_union`, `Regular.of_hilbert_le`, `Regular.extension` | Regularity/ |
| Lemma 5.1, and derivations | `RegularityExcludesFalls` | Falls |
| Proposition 6.1, Lemma 6.2 | `ExamplesFromACurve`, `IsWalk.injective` | Curve, Curve/Walks |
| Lemma 6.3, Proposition 6.4 | `large_of_budget`, `exists_goodPoints`, `exists_extension`, `exists_extension_closure` | Curve/Budgets, Points, Interpolation |
| Lemmas 6.5 and 6.6 | `exists_tree_solution`, `extends_of_generic` | Curve/Interpolation/Trees, Horace |
| The steps of Section 6.3 | `regularUpTo_of_products`, `exists_regular_products`, `regular_formAt`, `ExtendsFrom.alternating` | Curve/BinaryForms, Products, Duality, Alternating |
| Lemma 7.1 | `descent` | Thresholds/Above |
| The degree Kr/(2M) for one kernel vector | `OneKernelVector` | MinRank/Main |
| Theorems 9.2 and 9.3; the invariance that carries them to the left kernel and to other fixed bases | `ConcreteBound`, `AsymptoticBound`, `pr_transpose`, `pr_change_bases` | Guessing, MinRank/Sanity |
| Lemmas 10.2 and 10.4 | `RegOn.mono`, `Conditions.eventually_regular` | SecondExample/Monotone, Deformation |
| Lemma 10.5, Proposition 10.3 | `exists_frobenius_sequence`, `pr_not_reg_le` | SecondExample |
| Lemma 11.1 | `not_isDegreeFall`, `restrict_mem_mac` | Guessing/NoFalls |
| Proposition 11.2 | `pr_not_withstandsGuessing_le`, `InRange.pr_not_stronglyRegular_le` | Guessing/Certificate, Asymptotic |
| The identity of Appendix A | `both_kernels` | BothKernels |

## Where Lean and paper differ

- In Section 6, Lean builds the example over the larger of the two algebraically closed fields, and derives Proposition 6.4 for the smaller one separately. It obtains the polynomial Ŵ of Section 6.2 as a second resultant, expands in powers of φ − 1 in Lemma 6.5, divides a functional by the linear form before dividing its polynomial by UΔ, and gives the binary basis of the forms explicitly.
- For Theorem 9.2, the kernel checks its own list of cases, which is not that of `regularity.rs`. In Lean, "good" in Lemma 11.1 asks for regularity on the empty rectangles too, as that program does.
- Some steps are stated only in the form in which they are used: the three rules for quotient rings, Lemma 6.2 for endless walks, Lemma 6.3 as its consequences for the N conjugates, Lemma 10.5 as the existence of one such sequence, and Proposition 11.2 as regularity after every guess.
- Theorem 9.3 is stated with one constant in place of the limits, like Theorems 1.1 and 1.2. These two say explicitly that the system is not empty.
- The asymptotic statements say that a constant exists. The proofs give constants that are far from practical: C is at least 368,640/ε² in Theorem 1.1, 23,040/ε² in Theorem 1.2 and 10⁷ in Theorem 9.3, and the slope for M = n is below 10⁻⁶. At practical sizes, the content is in the finite bounds and in Theorem 2.1 combined with Proposition 6.1.

## What is not here

Theorems 9.2 and 9.3 are about the paper's model: the bases are fixed, all kernel vectors share one, and the cost is a count for a Macaulay matrix, not the running time of an algorithm. The predictions and sketches of Section 8 (2²⁷⁵, and the moves outside the model) and the experiment of Appendix A are not theorems, and are left out.

## Checking it

To check these proofs, run `python3 check.py no-early-degree-falls` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
