# The polynomial inverse theorem for the Gowers U⁴ norm, in Lean

The paper's theorems are proved here for every prime, and **nothing is assumed**. That includes the three published results that the paper cites: the entropic Balog–Szemerédi–Gowers lemma, the entropic form of the polynomial Freiman–Ruzsa theorem of Gowers, Green, Manners and Tao, and the polynomial inverse theorem for U³. The project uses Lean 4.34.1 and Mathlib.

## What to read

[Definitions](GowersFour/Definitions.lean) and [Statements](GowersFour/Statements.lean) take two pages between them. They import only Mathlib. [Main](GowersFour/Main.lean) proves each statement.

| Paper | Statement |
|-|-|
| Theorem 1.1(a), the inverse theorem for odd p | `InverseTheoremOdd` |
| Theorem 1.1(b), the inverse theorem for p = 2 | `InverseTheoremTwo` |
| Corollary 1.2, testing for cubics | `CubicTest` |
| Theorem 1.3, the linearity test in the rank metric, with its constant 10⁷ | `RankLinearityTest` |
| Theorem 2.1, Freiman–Ruzsa in the rank metric | `RankFreimanRuzsa` |
| Corollary 7.5, the linearity test in the worst case | `WorstCaseLinearityTest` |

Four files test the definitions and statements, mostly by proving the paper's remarks. They use one more definition, `Annihilated k P`, which says that the kth derivatives of P vanish.

- [Converse](GowersFour/Converse.lean): the phase of a polynomial of degree less than k, classical or not, has Uᵏ norm 1, and the norm of any function is at least its correlation with such a phase. A cubic always passes the test.
- [Nonclassical](GowersFour/Nonclassical.lean): the number of ones divided by 8 is a non-classical cubic, and its phase shows that Theorem 1.1(a) is false for p = 2, whatever the bound. One binary digit of the number of ones shows the same for Corollary 1.2. Correlation with a non-classical cubic does hold for p = 2, and this is `cubicTest_two` in Main.
- [Exponent](GowersFour/Exponent.lean): both parts of Theorem 1.1 fail for every exponent below 8 (Section 4).
- [Sanity](GowersFour/Sanity.lean): the map of Example 2.2 respects every quadruple up to rank 2, and when p = 2 it respects no quadruple of distinct points exactly. Squaring in a large field of odd characteristic is far from every affine map, and there are functions that agree with every cubic on barely more than 1/p of the inputs.

## The proof

Start at [InverseU4](GowersFour/InverseU4.lean), which puts the steps together. The paper's two ideas are `exchange`, where the variables trade places, and `rankMod_sub_estimate`, where one unwanted error is erased from each side of a matrix.

| Paper | Lean | Files |
|-|-|-|
| Theorems 5.1, 5.2 | `balog_szemeredi_gowers`, `polynomial_freiman_ruzsa` | [Marton](GowersFour/Marton.lean) |
| Theorem 5.3 | `inverseTheoremU3`, from `inverse_U3` | [Main](GowersFour/Main.lean), [InverseU3](GowersFour/InverseU3.lean) |
| Lemmas 6.1, 6.2; Theorem 2.1 | `exists_fit_of_graph`, `exists_near_constant`; `exchange`, `rank_freiman_ruzsa` | [FreimanRuzsa](GowersFour/FreimanRuzsa.lean) |
| Lemmas 7.3, 7.4; Proposition 7.1 | `exists_recurring` and `exists_popular`, `exists_glue`; `exists_correction` | [LinearityTest](GowersFour/LinearityTest.lean) |
| Lemma 8.2(a), (b), (c) | `twisted₃_eq_gowersNorm`, `Large.twisted₃_of_agree`, `twisted₃_of_affine` | [Correlation](GowersFour/Correlation) |
| Proposition 8.3 | `exists_trilinear` | [InverseU4](GowersFour/InverseU4.lean) |
| Lemma A.1; Proposition 9.1 | `exists_shrunk_subspace`; `exists_vanishing_product` and `slice_rank_le` | [SliceRank](GowersFour/Forms/SliceRank.lean) |
| Lemma 9.2, Proposition 9.3, Lemma 9.4 | `rank_skew_le`, `Large.exists_symmetric`, `Large.exists_balanced` | [Symmetry](GowersFour/Forms/Symmetry.lean) |
| Lemma 9.5 | `integrate_nonclassical` | [Integration](GowersFour/Forms/Integration.lean) |

Marton, FreimanRuzsa and LinearityTest each rest on a folder of the same name. The Ruzsa distance of Theorems 5.1 and 5.2 is defined in [Marton/Ruzsa](GowersFour/Marton/Ruzsa.lean). Finite probability distributions and their entropy come from the library `shared`.

## Where Lean and the paper differ

The six statements are those of the paper. The exponents of Theorem 1.1 and Corollary 1.2 and the rank in Corollary 7.5 are natural numbers, and the map of Theorem 2.1 is defined everywhere. None of this weakens the statements. Inside the proof:

- Section 6 fixes one point of the quadruple at the start, and leaves entropy once the matrices N_y are found. So it needs no independent copy of V, and Lemma 6.2 is proved with counts in place of entropy, for y uniform on a subspace and with other constants.
- Lemma 8.2 is proved for the degrees that are used. Its part (b) is for forms that agree on a subspace of small codimension, in place of small slice rank, and it has a larger polynomial loss. As a result, Proposition 9.3 and Lemma 9.4 have exponents 584 and 104 in place of 577 and 97.
- The rounds of the linearity test are replaced by one minimization.

The informal discussion is not formalized. It includes the rate at which a random function passes the test and the size of the exponent obtained. No theorem depends on it.

To check these proofs, run `python3 check.py gowers-u4-polynomial-inverse` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
