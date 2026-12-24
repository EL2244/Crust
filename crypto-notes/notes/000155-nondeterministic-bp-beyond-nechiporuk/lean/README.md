# Beyond Nechiporuk's bound, in Lean

Every numbered theorem, proposition and corollary of the paper is proved here, upper bounds included, and so is Nechiporuk's own bound. Nothing is assumed. The proofs use Lean 4.34.1 and Mathlib, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What to read

To trust the result, read four files in `Nechiporuk/`:

- `Definitions/Programs.lean`: graphs, paths, the kinds of program, and the least sizes RS, NBP, ⊕BP, AP and SP.
- `Definitions/Functions.lean`: the hard functions.
- `Definitions/Method.lean`: blocks, subfunctions and the matrix *M*<sub>*r*</sub>, needed only for the statements about the two methods.
- `Statements.lean`: the theorems, stated with the constant 0.27 wherever the paper gives one.

Mathlib provides walks and their weights, polynomials, determinant, permanent and rank. The shared library supplies polynomial time, which Theorem 9.1 uses, and `IsMultilinear`, which Proposition 10.3 uses.

`least_sizes_are_attained` shows that each model computes every function, so no bound holds for lack of programs. `Examples.lean` tries the definitions on small programs and builds the textbook ones, of size O(*n*²/log *n*) for two equal words, O(*k*⁴) for the determinant and *k*³ for connectivity. It proves NBP ≤ RS², and that the rank and the cover number of *M*<sub>*r*</sub> for two equal words are as large as the paper says. Its `exists_size_eq_two_mul_nodes` transfers the bounds for nondeterministic, parity and arithmetic programs, up to a factor of two, to programs whose size is the number of nodes that query a variable.

For the idea, read `RankBound/Steps.lean`, then `RankBound.lean`, `TwoEqualWords.lean` and `Determinant.lean`. Each file below puts its theorems together, and a folder of the same name, where there is one, has the details.

| Paper | Lean theorems | File |
|-|-|-|
| **Theorem 1.1**, and 5.1 | `two_equal_words_are_hard`, `two_equal_words_exactly` | `TwoEqualWords` |
| **Theorem 1.2**, and 7.1 | `determinant_is_hard`, `determinant_exactly` | `Determinant` |
| (4.1) | `relations_between_models` | `Models` |
| (4.2), its ceiling, and what it gives on the diagonals of a matrix | `nechiporuks_bound`, `nechiporuks_ceiling`, `nechiporukSum_matrix_le` | `NechiporuksMethod` |
| Lemmas 5.2, 5.4, 5.5, 9.4 | `card_exponents_le`; `rank_bound`, `cover_bound`; `le_reads_of_identifies`; `dimension_bound` | `RankBound` |
| Theorem 6.1, and what (4.2) gives for this function | `storage_access_exactly`, `_without_cycles`, `_with_cycles`, `_unambiguously`; `exists_le_nechiporukSum` | `StorageAccess` |
| Lemma 6.5 | `exists_spanProgram` | `Constructions/SpanPrograms` |
| Theorem 8.1 | `systems_paths_and_triangles` | `PathsAndTriangles` |
| Theorem 8.2, Corollary 8.3(b) | `connectivity_is_hard`, `non_connectivity_is_hard`, `cycles_help_connectivity` | `Connectivity` |
| The rest of Corollary 8.3 | `span_programs_help`, `gaps_between_models` | `Gaps` |
| Theorem 9.1 | `multilinear_polynomial_is_hard` | `Multilinear` |
| Theorem 9.2 | `permanent_is_hard` | `Permanent` |
| (5.3) summed; Propositions 10.1, 10.3 | `the_method`; `ceiling_for_boolean_inputs`, `_covers`, `_polynomials` | `Ceiling` |

## Where Lean and the paper differ

In the statements:

- A graph may have edges into its source and out of its sink, and the two may coincide. This only strengthens the lower bounds. Networks and arithmetic programs have upper bounds as well, and for them `exists_proper_terminals` shows that allowing this does not change any size.
- In Theorem 9.1 the formula is a sum of monomials, written by a polynomial-time Turing machine. The statement asserts that such polynomials exist, as the theorem in the paper does. The one in the proof is a variant of the paper's, with a variable for each value of a group of three bits in place of *x* and 1 − *x*.

The proofs follow the paper's plan, but some auxiliary lemmas are replaced, so the printed forms of these are not checked:

| Paper | Here |
|-|-|
| Lemmas 6.2 and 6.4, substitution into a network for one pair | The trees for the address are built in from the start. |
| Lemma 6.3, the Sylvester graph | Explicit induced matchings, which join (*i*, μ<sub>*i*</sub>) to μ with bit *i* flipped |
| Lexicographic leading monomials | Weights *c* − (*i* − *j*)² |
| Lemmas 8.4 and 8.5, Behrend and Beneš | Behrend's sphere in (ℤ/2*D*)<sup>*n*</sup>, and layers that add a vector one coordinate at a time |
| Random blocks | Translates of one block |
| Lemma 9.5, the detecting matrix | Lindström's matrix, in closed form |
| Lemma 9.6, rosettes | Rings of switches, checked by calculating with elements of square zero |
| Lemma 9.7, selecting a submatrix | `select`, in which the entries other than literals may be any elements of the ring that holds the entries of *X* |
| Small programs for short blocks; Lemma 10.2 | A direct count of monomials; det(*M* + *UW*) = det *M* · det(1 + *WM*⁻¹*U*) |

Not formalized are the results that the paper quotes only for comparison. From its closing remark, that the ceilings also hold for a random block, only the bound for each block is formalized, in `one_block_is_linear` and `one_block_is_linear_det`, and the averaging is left out.

To check these proofs, run `python3 check.py nondeterministic-bp-beyond-nechiporuk` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
