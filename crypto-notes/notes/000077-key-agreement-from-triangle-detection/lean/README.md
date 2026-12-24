# Key agreement from finding a triangle, in Lean

This project proves the theorems of the paper in Lean 4.34.1 with Mathlib. No published result is assumed: the appendix's
bounds on matrix multiplication are proved here too, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

A polynomial gap depends on the model of computation, so all costs are those of actual Boolean circuits or word-RAM programs. Every
statement holds for circuits, for programs and, in addition, for circuits that one machine prints. Where hardness is assumed, it
may be assumed at infinitely many sizes or at all large sizes, and security follows at the same kind of sizes. One model serves
the hypothesis, the eavesdropper and the parties, so in the first model the parties' circuits need not be explicit;
`ExplicitParties` and `ExplicitTrichotomy` let the parties be programs. All exponents of matrix multiplication, the algebraic
ones included, are over the field with two elements.

## What to read

Only [Statements.lean](TriangleKeys/Statements.lean) and the six short files in [Definitions](TriangleKeys/Definitions) must be trusted, along with Mathlib and the definitions that they import from [shared](../../000017-index-of-encryption-and-complexity-notes/lean/shared): finite distributions, negligible functions and advantage, circuits, the word RAM, polynomial time on a Turing machine with its encodings, tensor rank and the algebraic exponent ω. Mathlib provides graphs, cliques, matrices and the construction of the field. The statements on Construction 2.1 need only four of the six files: `Algorithms`, `Problems`, `Security` and `Construction`, in this order.

| Paper | Statement |
|:-|:-|
| The three alternatives of the introduction | `Trichotomy` |
| Theorem 2.2, and every security exponent below ω/ω′ | `MainTheorem`, `CostOfTheParties` |
| Both with explicit parties (Section 9.2) | `ExplicitTrichotomy`, `ExplicitParties` |
| Alice's message is a public key; the one-way function | `PublicKey`, `OneWayFunction` |
| Theorem 9.3, and every security exponent below β<sub>τ</sub>/ω′; the threshold 4 − 4/ω | `FixedHardness`, `ExponentFromHardness`, `Threshold` |
| Inequality (2.2); Lemma 9.2 | `ExponentsOfProducts`, `TrianglesFromProducts` |
| The two classical attacks; the gap is below 1.19, and vanishes if ω = 2 | `Attacks`, `GapIsSmall` |
| Theorem 8.9; Lemma 8.5 and Corollaries 8.10 and 8.11 | `Reduction`, `AnyPattern` |
| Theorem 9.5; Theorem 10.1, whose hypothesis is false if ω = 2 | `UnequalBlocks`, `FourCliques`, `FourCliquesFromProducts` |
| Table 1 | `RectangularProducts` |

[Sanity.lean](TriangleKeys/Sanity.lean) lists tests of the definitions. Inputs and messages are written injectively, the models charge for reading
and for randomness, and the parties' algorithms, with their negligible errors, are as secure as the protocol. The hypothesis on
triangles is proved true for τ < 2 and false for τ > ω, and the theorems use it in between. A protocol fails the games if it gives its key away or if the parties do not agree.

## The proof

The idea is in `Reduction/Masking` and `Reduction/Simulation` (a known value at an unknown index), `Triangles/Costs` (one product
serves a row of triples) and `Triangles/SquareBlocks` (the total (3.2)). [Main.lean](TriangleKeys/Main.lean) names the proof of each
statement.

| Folder | Contents |
|:-|:-|
| `Protocol` | Lemma 8.5 (`close_idealSession`, `negligible_slack`, `Evaluates.works`), the hybrid argument, inverters and the attacks, of which the one that imitates Bob works for any tables (`Evaluates.exists_eve`) |
| `Reduction` | Lemma 8.6 (`Layout.isolation`), Lemma 8.8 (`value_hide`, `law_hide`, `computes_hide`), and `Layout.algorithm`, which is right (`algorithm_right`) and has the cost (8.4) (`samples_algorithm`) |
| `Layouts`, `Triangles`, `FourCliques` | Cliques as solutions, Lemma 9.1 (`BlockSizes.hasExponents`), Lemma 10.2 (`Four.hasExponents`), and the choice of blocks |
| `Products` | From ω, ω′ or a bilinear identity to an algorithm for a product of a given shape |
| `Appendix` | Lemma A.1 (`sum_inequality`), Lemma A.2 (`laser`), Proposition A.3 (`bilinearExponent_le_bound`) and the numbers |
| `Models`, `Cost` | Seven rules that all the models obey, and a calculus on top of them, so that each algorithm is written once; the cost of reading an input, which gives 2 ≤ ω′ |

Some routine steps take another route, which their files describe. For example, a majority vote replaces Freivalds' check, random
buckets replace the sorting of candidates, and the laser method uses typical sequences in place of exact frequencies. Behrend's
theorem comes from Mathlib.

## Where Lean and the paper differ

- The paper quotes the published bound ω < 2.372, which makes its threshold 2.314. Lean proves ω < 2.376, and so has 2.317. The
  numerical remarks that rest on other published or announced bounds, such as ω ≤ 9/4, are left out.
- Construction 2.1 is defined for every side *s*, which it rounds up to a power of two. `Withstands.powers_of_two` and
  `OneWay.powers_of_two` restrict the conclusions of Theorems 2.2 and 9.3 to the powers of two again.
- Theorem 8.9 is stated for a family of sizes, with costs Õ(*n*<sup>*a*</sup>) and with 1/ε computed from *n* in time Õ(1), as the
  paper uses it. The statement says that the algorithm exists, and `Layout.algorithm` shows how it calls the eavesdropper. Her cost is
  bounded on every pair of messages of the right form, so the reduction never has to stop her.
- Five lemmas are proved in the form in which they are used: 8.8 without the renaming by *d*, which is done before masking; 9.1 for
  classes of *n* vertices, with the second of the two shapes for a mask on classes 2 and 3; 10.2 for the enlarged layout of
  Theorem 10.1; A.1 for rank in place of border rank; and A.2 for distributions of product form.
- Remark 9.4, on odd characteristics, is left out. So are the remarks of Section 5 on quantum computers and on concrete sizes, and
  those on how the hypotheses might fail other than by fast products. `FourCliquesFromProducts` computes the product of Section 5
  by *n* square products or by a bilinear algorithm.

## Checking

[project.json](project.json) lists the theorems and steps that are checked. Lean's kernel evaluates all the numerical inequalities.

To check these proofs, run `python3 check.py key-agreement-from-triangle-detection` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
