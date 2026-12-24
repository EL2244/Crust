# The Lean proofs

This folder proves the theorems of [the paper](../multiplicative-complexity-lower-bound.pdf): the argument with two inputs, the bounds for monomials, the disperser with only 3*n*/2 gates, and hardness on average. It uses Lean 4.34.1 and Mathlib.

## What is assumed

One published theorem is a hypothesis: Li and Zhong's explicit non-malleable extractors for dimension O(log *n*). It is `LiZhong` in the statements. The extractor is that of their Definition 4, with one output bit. Their Theorem 8 gives an explicit construction for dimension *c* log *n* and writes the error as O(1), and Theorem 6.5 of the full version allows any constant error, for a dimension *m* that their Algorithm 6 sets to O(log *n*). The hypothesis joins the two and asks for some error below 1/2. Only Corollary 1.3, the bound 3*n*/2 − O(log *n*), depends on it, and the proof uses it only for the shifts *x* ↦ *x* + *d*. With nothing assumed, `explicit_at_primes` gives a function that a Turing machine computes in polynomial time and that needs 3*n*/2 − O(*n*<sup>2/3</sup>) AND gates at prime lengths.

## What to read

[`Statements.lean`](AndGates/Statements.lean) and [`Definitions.lean`](AndGates/Definitions.lean) say what is proved. Theorem 5.3 and Remark 5.4 also need [the construction](AndGates/Definitions/Construction.lean). Boolean circuits, polynomial time and finite probability are those of the shared library. Affine subspaces, fields and the trace are Mathlib's, and the paper's derivative is Mathlib's forward difference `Δ_[d] f`. Multiplicative complexity is the least number of AND gates in a circuit of ANDs, XORs and constants, and a field may be written in any basis. Construction 5.2 reads a string as a polynomial by cutting it into consecutive pieces, with one arbitrary basis for each field and any linear identification in its last step.

The proof to read first is [`TwoInputs.lean`](AndGates/TwoInputs.lean), which has the main argument in about 150 lines. It uses the paper's form of a circuit, from [`Wires.lean`](AndGates/Circuits/Wires.lean).

| Paper | Lean theorem | Proof |
|-|-|-|
| Lemma 2.2, Theorem 1.2 | `two_inputs`, `dispersers_need_gates` | [`TwoInputs`](AndGates/TwoInputs.lean) |
| Corollary 1.3 | `explicit_lower_bound` | [`NonMalleable`](AndGates/NonMalleable.lean) |
| Theorem 3.1, for every α ≠ 0, each output bit, and the whole map | `degree_four`, `degree_five`, `growing_degree` | [`Monomial`](AndGates/Monomial.lean) |
| Theorem 3.3, Corollary 3.4 | `moore_form_nonzero`, `monomial_count` | [`Monomial`](AndGates/Monomial.lean) |
| 32 gates on 31 bits, 1312 on 1009 | `monomial_examples` | [`Monomial`](AndGates/Monomial.lean) |
| The function of Theorem 3.1(iii) with α = 1 is explicit, and so is the whole map | `explicit_at_primes`, `explicit_map_at_primes` | [`AndGates`](AndGates.lean), from [`Explicit`](AndGates/Explicit.lean) |
| Theorem 4.1 | `cheap_disperser` | [`Tight`](AndGates/Tight.lean) |
| Theorems 5.1 and 5.3, Remark 5.4 | `hard_on_average`, `correlation_bound`, `correlation_example` | [`Average`](AndGates/Average.lean) |

The paper's other lemmas are steps of these proofs, sometimes in an adapted form, and comments give their numbers. Eight more theorems, in [`Checks`](AndGates/Checks.lean), test the definitions. Every map has a circuit; the functions that need no AND gate are the affine ones; the product of *n* bits needs exactly *n* − 1; explicit families need only polynomially many gates, while some functions need about 2<sup>*n*/2</sup>; the fields exist; so do the choices in Construction 5.2, for all parameters that Theorem 5.3 admits; and for large *n* some function is an extractor of the kind that Li and Zhong make explicit. [`Examples`](AndGates/Checks/Examples.lean) has objects that meet the definitions and objects that fail them. The product of two bits, for instance, is a disperser for dimension 2 but not 1, and every function is an extractor with error 1/2.

## Where the proofs differ from the paper's

- The paper cites Shoup for constructing fields in polynomial time. This is proved here for odd degrees, and Theorem 5.1 uses only those. Its function is that of Construction 5.2 (`construction_hard_on_average`), its element θ is found by a search, and its parameters are fixed where the paper lets β be small enough. The statement asserts some δ > 0 for all large *n*; in the proof, δ is 10<sup>−10</sup> and *n* is at least 10<sup>16</sup>.
- Section 3 argues about runs of zeros where the paper uses skew polynomials.
- The lemmas of Section 4 are proved for general sizes, and a few inner parameters are rounded differently.
- Section 5 has a table for every vector ψ₀, where the paper has one for every coset, and Lemmas 5.9 and 5.11 count entries instead of conditioning. Lemma 5.5 is proved by squaring the sum.

The formalization does not cover Example 2.1, the remark in Section 2 about reversing the order of the two savings, or results that appear in the paper only as background, such as the complexity of almost all functions.

To check these proofs, run `python3 check.py multiplicative-complexity-lower-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
