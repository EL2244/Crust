# Linear locally decodable codes over the reals have superpolynomial length: the Lean proof

Every numbered result of the paper is proved, over both ℝ and ℂ. Nothing is assumed beyond Lean's three standard axioms.
The proof uses Lean 4.34.1 and Mathlib.

## What to read

To trust the results, read [Definitions](RealLDC/Definitions.lean) and [Statements](RealLDC/Statements.lean), about 200
lines together. They are written in Mathlib's terms. The one exception is the decision tree, `QueryAlg` with its `run` and
`AtMost`, which is a dozen lines of `Shared.Cryptography.Definitions.Queries`.

The decoder is as general as in the paper. It may be adaptive and nonlinear, it draws its random choices from any
probability space, and it needs to succeed only with some positive probability. The bound on its queries matters only in the
runs that succeed, and reading an entry again is free (`isLocallyDecodable_of_reads`). By `isLocallyDecodable_iff`, such a
decoder exists exactly when, after any ρn positions are erased, each message symbol is a linear combination of at most q of
the remaining positions. `superpolynomial_rows` states the title in this form, for a real matrix.

Examples show that the definitions can be met: the Hadamard code, the repetition code, and a matching vector family with
its code. [Sanity](RealLDC/Sanity.lean) shows that the hypotheses of Theorems 1.2 and 4.1 hold together, that correctable
codes with three queries have every dimension, and that codes fail the definition when they leave the decoder to guess,
tolerate no error, or need more queries.

To see why the results are true, start with `TargetHypergraph.bound` in [Hypergraph](RealLDC/Hypergraph.lean), which puts the
argument together in a page. The lemmas of Sections 5 to 8 are stated beside their proofs, with the definitions that they use.

| Paper | Theorem in `RealLDC` | File |
|-|-|-|
| Theorem 1.2, the length | `length_bound` | Codes/Length |
| Equation (1.1), the exponent | `exponent_bound` | Codes/Length |
| The title | `superpolynomial_length` | Codes/Length |
| Section 1, no gain until log k exceeds 2^48 | `no_gain` | Remarks |
| With three queries and 1% of errors, length above k² once log k ≥ 2^49 | `gain` | Sanity |
| Section 1, messages of bits would need only one query | `bits_decodable` | Remarks |
| Corollary 1.3, matching vector families, and their code | `matching_vector_bound`, `matching_vector_code` | Codes/MatchingVectors |
| Section 2.1, the Hadamard code | `hadamard_code` | Codes/MatchingVectors |
| Section 3, correctable codes have dimension n^o(1) | `correctable_dimension_bound` | Codes/Correctable |
| Section 3, no families of size 2^s in dimension O(s log s) | `no_nearly_exponential_families` | Codes/MatchingVectors |
| Theorem 4.1, with the paper's constants | `hypergraph_bound` | Hypergraph |
| Lemma 4.3, and a converse | `decoder_gives_matchings`, `matchings_give_decoder` | Codes/Decoders |
| Proposition 4.4 | `matchings_bound` | Codes/Length |
| Section 4.3, inner products with r values | `few_values_bound` | Codes/MatchingVectors |
| Lemma 5.1, blocks that expand | `exists_partitions` | Partitions |
| Lemma 6.1, correlation | `Expands.corr_sq_le` | Walk |
| Lemmas 6.2 and 6.3, the walk spreads | `Expands.logb_concentration_avg_le`, `Expands.iterate_avg_le` | Walk/Step, Walk/Kernel |
| Lemma 7.1, shrinking | `exists_shrinking` | Shrinking |
| Lemma 8.1, Pythagoras for the components | `one_sub_inv_le_sum_Y` | Components |

## Where Lean and the paper differ

The proof follows the paper section by section, with these changes.

- It treats ℝ and ℂ together, so Theorem 4.1 and Proposition 4.4 are stated for both.
- Corollary 1.3 is the case r = m of the bound for inner products with r values.
- Lemma 5.1 bounds the gains in entropy directly, without conditional entropies. Its part (c) is proved whenever I ∪ J has at least two elements.
- Lemma 6.2 sums over levels that are powers of two, where the paper integrates. The bound is the same.
- Lemma 6.1 uses the Cauchy–Schwarz inequality at each step of the walk, in place of Hölder's inequality on its spectrum.
  So it does not need the operator M, and uses Lemma 6.3 as in the last line of its proof, for two walks that meet.
- Lemma 7.1 is proved for any positive nondecreasing sequence with A₁ = 1. Of the equations (7.5) and (7.6), only the
  inequality that the argument needs is proved.
- Lemma 8.1 gives formulas for the projections onto the components, in coordinates that need no square roots.
- The empty set of queries is included among the sets, with a zero component.

## What is not formalized

The informal argument of Section 2 and its examples, apart from the Hadamard code, and the results of other authors that are
quoted for comparison.

To check these proofs, run `python3 check.py real-ldc-superpolynomial-length` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
