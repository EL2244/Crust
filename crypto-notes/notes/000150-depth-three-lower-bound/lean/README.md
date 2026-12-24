# Depth-three circuits beyond 2^√n, in Lean

This project proves the three theorems of the paper's introduction, with the paper's constants, in Lean 4.34.1 with Mathlib. Nothing is assumed, and the only axioms are Lean's three standard ones.

- **Theorem 1.1.** An explicit cubic polynomial over F₂ has depth-three size between 2<sup>(1−o(1))√(*n* log *n*)/500</sup> and 2<sup>(1+o(1))√(*n* log *n*)</sup>. The witness in the proof is the paper's polynomial, up to the order of its variables (`size_three_hardPolynomial`). That its degree is at most three, and that a Turing machine evaluates it in polynomial time, are part of the statement.
- **Theorem 1.2.** At every depth *D* ≥ 3, such a polynomial needs 2<sup>Ω((*n* log *n*)<sup>1/(*D*−1)</sup>)</sup> gates. The statement includes the matching upper bound from the end of Section 11.
- **Theorem 1.3.** The middle coefficient in a product of three polynomials needs 2<sup>Ω(√(*n* log *n*))</sup> gates at depth three.

## What to read

[Definitions.lean](DepthThree/Definitions.lean) and [Statements.lean](DepthThree/Statements.lean), about 150 lines in all. They also state Lemma 7.1, Theorem 6.2 and Proposition 10.3 as the paper does. Mathlib defines real powers, logarithms, limits, F₂ and the total degree of a polynomial. The shared library defines circuits, CNFs, polynomial time, finite probability and random restrictions, and also proves the switching lemma and the Chernoff bounds. Of these, the three theorems mention only circuits (`InSizeDepth`), polynomial time (`PolyTime`) and two one-line definitions (`HasDegreeLE`, `cubePoint`).

A gate here may negate its arguments and its result, while the paper's circuits negate only variables. So the lower bounds are a little stronger than the paper's. The upper bounds carry over with a factor 2, which the exponents absorb. [Sanity.lean](DepthThree/Sanity.lean) proves the conversion in both directions, that the quantity in Lemma 7.1 is the paper's μ, that the groups partition the variables, and that the function of Theorem 1.3 is a coefficient of a product. It also has objects that fail: parity is explicit but stays below the depth-three lower bounds, a product of four variables is not cubic, and the form with all coefficients zero is an exception to Theorem 6.2.

## Where the proofs are

| Paper | File | Name |
|:-|:-|:-|
| Theorems 1.1, 1.2, 1.3 | Main | `main_theorem`, `every_depth`, `product_of_three` |
| Lemma 6.3, from a circuit to a CNF | Cover | `size_three_of_uncorrelated` |
| Lemma 7.1, subtracting the wide clauses | WidthReduction | `width_reduction` |
| Lemma 8.2, splitting at rare patterns | Decomposition | `decomposition` |
| The union bound over closures | UnionBound | `union_bound` |
| Lemmas 9.1 and 9.2, the random form | RandomForm | `pr_orthogonal_le`, `pr_form_correlated_le` |
| Proposition 10.2 and Theorem 6.2 | Parities | `defeatsWide_of_defeatsNarrow`, `correlation_bound` |
| Proposition 10.3 | SizeOfForm | `size_of_form` |
| Padding, degree, polynomial time | Explicit | `isExplicitCubic_hardPolynomial` |
| Section 11 | Cover, GreaterDepth | `size_of_uncorrelated_after_restriction`, `eventually_size_deep_ge`, `eventually_size_deep_le` |
| Theorem 12.3, and the product as an instance | Product/Criterion, Product | `criterion`, `nearOrthogonality_tripleProduct` |
| Lemma 12.5 | Product/Golomb, Product | `pr_far_from_golomb`, `pr_no_golomb` |
| Lemma 12.6 and Lindsey's lemma | Product/Hankel | `pr_rank_small`, `lindsey` |

## Where Lean and the paper differ

The differences are all in intermediate steps.

- Lemma 6.3 is stated along with its use: a function whose correlation with *k*-CNFs is at most 2<sup>−*k*</sup> needs about 2<sup>*k*</sup>/8 gates and inputs together.
- Lemma 7.1 is proved from one round of corrections, in the form *M* ≤ μ + *M*/2, and not by summing over chains.
- Lemma 8.2 bounds the number of pieces by (2*ed*/*u*)<sup>*u*</sup>, the usual estimate of the paper's sum of binomial coefficients.
- Lemma 9.1 is proved for all blocks at once. Lemma 9.2 is proved for the blocks of Definition 6.1, and it bounds the correlation with any set instead of the bias on a large one. So small pieces are not discarded, and Sections 10 and 12 share a single union bound. Proposition 10.2 starts from inequality (10.3) with the factor 2 that this union bound gives, rather than 3.
- In Section 11 the number of groups is ⌈(*m* log *m*)<sup>1/(*D*−1)</sup>⌉. Lemma 12.5 is stated for one interval and Lemma 12.6 for any ruler, both with their parameters left free. They are applied to a matrix with twice as many rows as columns, which changes the constants.

The remarks of Section 5 on the limits of the method, and the closing remark on circuits of size 2<sup>O(*n*<sup>2/3</sup>)</sup> for the product, are not formalized.

To check these proofs, run `python3 check.py depth-three-lower-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
