# Counting cliques faster than one matrix product, if ω > 2

Both theorems of the paper, and their consequences for the *k*-clique hypothesis, are proved completely and without assumptions. The running times are those of an actual word RAM program and count everything, including the batches, the indices and fast matrix multiplication itself. The project uses Lean 4.34.1 and Mathlib.

## What to read

`CliqueCounting/Definitions.lean` and `CliqueCounting/Statements.lean`, about 170 lines together. Mathlib provides graphs, cliques, matrices, polynomials and O(·). The shared library supplies the word RAM (`WordRAM`, `WordMachine`), arithmetic circuits
(`ArithCircuit`) and ω (`Tensors`).

| Paper | Statement | Proved in |
|-|-|-|
| Theorem 1.1 | `FasterThanOneProduct` | `Time` |
| Remark 5.1, the bound for all large *k* | `SavingGrowsLinearly` | `Time` |
| Both forms of the hypothesis need ω = 2 | `HypothesisNeedsOmegaTwo` | `Time` |
| Theorem 1.2, and the sentence after it | `AnyField`, `BelowFieldExponent` | `Operations` |
| Multiplication is a black box | `BlackBox` | `Operations` |
| Section 2.5, no saving for triangles | `NoSavingForTriangles` | `Triangles` |

Four more statements test the definitions. The clique sum counts cliques, the word RAM attains the bound of Nešetřil and Poljak,
it cannot detect cliques with an exponent below two, and ω, which is defined by rank, is also the exponent of circuits over ℚ.
`Sanity` has more tests. The hypothesis holds for *k* = 2, fails for *k* = 1 and implies its weaker form; a program takes no advice; circuits over every field need the exponent two for the clique sum; and a program with calls becomes a circuit over any field. `time_hierarchy`, from the shared library, shows that the word RAM pays for computing and not only for reading.

## The proof

Start with `Algorithm`, where the pieces are put together.

| Paper | Lean | Module |
|-|-|-|
| Lemma 3.2 (a), (b), (c) | `Grid.card_kept_le`, `Grid.card_label_le`, `Grid.kept_cross` with `Batching.Together.induced_matching` | `Batching.Grid`, `Batching` |
| Computing the batches | `exists_batching` | `Batching.Computing` |
| Lemma 4.2 | `Weights.Φ_eq` | `Algorithm.Identity` |
| Lemmas 4.3 and 4.4 | `has_mainTerm`, `has_correction` | `Algorithm.Cost` |
| Proposition 4.1, and with τ = 3 the operations in Remark 5.2 | `Model.Multiplies.sums`; as printed, `operations_le` | `Algorithm`, `Operations` |
| Theorem 1.1 and Remark 5.1 with ε = η(ω − 2)/2 | `countsCliques_saving`, `countsCliques_saving_large` | `Time` |
| The times in Remark 5.2 | `schoolbook` | `Schoolbook` |
| ε < 10⁻²⁹ if ω ≤ 2.38, and ε < 10⁻⁴³ if ω ≤ 9/4 | `Grid.saving_lt`, `Grid.saving_lt_of_quarter` | `Batching.Grid` |

The algorithm is written and analysed once, for an abstract measure of cost (`Model`). Circuits and the word RAM are two instances
(`Model.Circuits`, `Model.WordRAM`), and both get their fast products from `Model.FastMultiplication`. `Background` has general lemmas.

## Where Lean and paper differ

- The batches and the sets *I*(*u*, *v*) are handled as matrices of zeros and ones, not as lists, and are found in time *n*⁴, where the paper has *n*² and *n*³. The final bounds are the same.
- The word RAM computes with integers and divides out denominators, where the paper computes modulo a number.
- For Remark 5.1 the vertices are grouped inside the algorithm, and no new graph is built.
- The claim about triangles is proved directly from the derivatives of a circuit, without the theorem of Baur and Strassen.
- In Theorem 1.2, both in the hypothesis and in the conclusion, a circuit has to give the right values on inputs from the field. Over a finite field this asks for less than computing the polynomial. The programs of `BlackBox` and the circuits of
  `below_field_exponent_polynomial` compute the polynomial.
- "On top of any method of multiplying" and "without fast matrix multiplication" have no formal definition, and are captured only
  indirectly. As bare statements, the bounds of Remark 5.2 would also follow from Strassen's algorithm, and the bound of
  Theorem 1.2 from one product with a faster method whenever τ > ω<sub>F</sub> + ε/*K*. `BlackBox` says more: the programs that achieve
  these bounds also save a power of *n* when products are charged an exponent close to two. If ω > 2, no program does that for
  triangles, whatever method it builds in (`no_saving_on_calls_for_triangles`). And the module `Schoolbook` imports no fast
  multiplication.

Not formalized is the cited work that the paper only discusses: the bound ω < 2.38; the announced value ω = 9/4, which meets the
condition ω > 2; the clique algorithms of other authors, among them the one that refutes the hypothesis for *k* = 9, and its weaker
form, whatever the value of ω; rectangular products for *k* not divisible by three; and the reduction to parsing.

To check these proofs, run `python3 check.py clique-counting-beats-matrix-product` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
