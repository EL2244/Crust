# Three-query local correction in Lean

This project proves the paper's theorems from the definition of a locally correctable code: the bound of O(log² *n*) bits for all codes with three queries, the bounds for linear codes over finite and arbitrary fields, the bounds for more queries, and the constructions. Nothing is assumed. The quantum argument and the theorem on rainbow cycles are both proved here.

## What to read

`ThreeQueryLCC/Definitions.lean` and `ThreeQueryLCC/Statements.lean`, about 160 lines together, say what is proved. A corrector is a probability distribution on adaptive decision trees, and need not be smooth, linear or free of error. The project uses Lean 4.34.1 and Mathlib. Decision trees (`QueryAlg`), distributions (`Law`), linear codes and Reed–Muller codes come from the shared library, and every other notion is Mathlib's.

| Paper | Statement | Proof |
|:-|:-|:-|
| The title, for fields with at least four elements, error fraction at most 1/12 and the lengths of Reed–Muller codes | `ReedMullerIsOptimal` | `Corollaries.lean` |
| Theorem 1.2: all codes | `ThreeQueryBound` | `Correctors/ThreeQueries.lean` |
| The same, as a bound on the length | `ThreeQueryLength` | `Corollaries.lean` |
| Theorem 1.3: linear codes over a finite field | `FiniteFieldBound` | `Linear/FiniteField.lean` |
| Theorem 1.4: linear codes over any field | `AnyFieldBound` | `AnyField/Theorem.lean` |
| Theorem 1.5: a code over every field | `CodesOverEveryField` | `Constructions/Grid.lean` |
| Reed–Muller codes of degree *d* take *d* + 1 queries, over fields with at least *d* + 2 elements | `ReedMullerIsCorrectable` | `Constructions/ReedMuller.lean` |
| Theorem 5.1: more queries | `ManyQueryBound`, `ManyQueryLinearBound` | `Correctors/ManyQueries.lean` |
| Proposition 12.2 and the remark after it: the bounds are attained | `FiniteFieldBoundIsTight`, `ThreeQueryBoundIsTight` | `Constructions/Tight.lean` |
| Definition 1.1: finitely many coins are enough | `AnyCoinsWillDo` | `Coins.lean` |

The theorem that proves `ThreeQueryBound` is `threeQueryBound`, and so on. Definition 1.1 appears twice. `IsLCC` draws the tree from a distribution with finite support and bounds its queries on every word. `IsLCCWithAnyCoins` takes coins from any probability space and bounds the positions read only on words near a codeword. The two agree over a finite alphabet, and Theorem 1.4 is stated for the second. `Sanity.lean` tests the definitions on codes and families that meet them and on some that fail.

## Following the proofs

Start with `Linear/Process.lean`, which shows where the two logarithms come from. The proof for nonlinear codes has three parts, which meet in the notion of a quadratic family of matrices (`Quadratic/`). A corrector gives such a family, with a fixed vector for each codeword (`Correctors/Odd.lean`). Measuring copies of a state finds a direction in which many of the matrices are large (`Guess/Guess.lean`). A bounded number of such directions locate the fixed vectors (`FixedVectors/Rounds.lean`).

| Paper | Folder | Lean |
|:-|:-|:-|
| 6.1 to 6.3 | `Linear/` | `IsLCC.exists_recovery_sets`, `HasTriples`, `exists_normal_form` |
| 6.4, 6.5, 6.7 | | `le_potential_addColumn`, `confusion_le_blur`, `exists_summand` |
| 6.6 and 6.8, with the paper's constants | | `HasTriples.finrank_le_of_binary`, `HasTriples.finrank_le_of_finite` |
| 7.1, 7.3, 7.4 | `Quadratic/` | `Realization.noise_eq`, `IsQuadratic`; `.average`, `.const_mul`, `.mul_const`, `.transpose`; `.mul`, `.pow` |
| 7.5, 8.1, 8.2, 8.4 | `Correctors/` | `Readable.isQuadratic`, `IsSmooth`, `isSmooth_of_isLCC`, `HasFixedVectors.bits_le` |
| 8.3, with Section 13 | | `smoothBound_odd`, `smoothBound_even` |
| 9.1, 9.2, 10.1 | `Guess/` | `path_sub_le_gain`, `exists_guess`, `exists_common_direction` |
| 10.2, 10.3, 7.2 | `FixedVectors/` | `exists_large_trace`, `compression`, `few_fixed_vectors` |
| 11.1, 11.2 | `AnyField/` | `dim_le_of_hasTriples`, `dim_le_of_reducible` |
| 11.3 to 11.5 | | `rainbow_cycles`, `Unavoidable.linkedPair`, `exists_reducible` |
| 12.1 | `Constructions/` | `exists_quadraticCodes` |

## Differences from the paper

The numbered results in the first table are as printed, and so are Theorems 6.6, 6.8, 7.2, 8.3 and 11.1. The lemmas are proved in the cases that are used, often with other constants, and a few by another route.

- **Section 9** has the same plan: a stall, a balance and a count. But resolvents and a least-squares formula for conditional entropy replace imaginary powers, the contour integral and strong subadditivity, and a bound on a trace replaces Holevo's. So Lemmas 9.1 and 9.2 have counterparts here, and are not proved as printed.
- Proposition 10.1 assumes that the two factors of each matrix are given, not that its trace norm is bounded.
- In Sections 8 and 13, comparison with a real polynomial replaces Brouwer's theorem. Lemma 7.5 uses Schur's test, with a bound on the overlaps of the terms in place of (Degrees), and Lemma 10.2 uses Newton's identities.
- A "cycle" in Lemma 11.3 is a nonempty set of edges that has at least as many edges as vertices. Such a set contains a cycle in the usual sense (`Cyclic.not_isAcyclic`).
- Proposition 12.1 is proved for simpler quadratic codes, whose dimension is smaller by a constant factor. Its exact parameters are not formalized.

To check these proofs, run `python3 check.py three-query-lcc-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
