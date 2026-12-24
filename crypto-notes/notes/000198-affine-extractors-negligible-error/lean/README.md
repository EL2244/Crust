# The Lean proofs

This folder proves the theorems of [the paper](../affine-extractors-negligible-error.pdf), running times included. The headline is that one polynomial-time Turing machine extracts ⌊0.9*k*⌋ bits, with negligible error, from every affine source of dimension *k* ≥ (log *n*)<sup>100</sup>, once *n* is large.

Nothing is assumed. The results that the paper's proofs cite are proved too: Shoup's construction of finite fields, for the prime degrees that are used (`Fields`), Rado's theorem (`Pattern/Rado`), the two linear condensers (`Folded`) and, in the shared library, Trevisan's extractor. Dirichlet's approximation theorem and Bertrand's postulate come from Mathlib.

## What to read

[`Definitions.lean`](AffineExtractors/Definitions.lean) and [`Statements.lean`](AffineExtractors/Statements.lean) have under 300 lines together, and the main theorems need only the first section of each. Subspaces, polynomials, fields and traces are Mathlib's. The shared library defines finite distributions and statistical distance, the degree of a function, and polynomial time on a Turing machine.

[`Sanity.lean`](AffineExtractors/Sanity.lean) shows that the hypotheses can be met, that the definition of an extractor agrees with a count of points in Mathlib's affine subspaces, and that the definitions can fail. No parity is an extractor for dimension *n* − 1 with error below 1/2, and no extractor with error below 1/2 outputs more than *k* bits. No map to *m* bits with an affine derivative is a directional extractor for dimension *n* − *m* with error below 1 − 2<sup>−*m*</sup>, and no function is uncorrelated with its own degree. An explicit family runs in time polynomial in *n* and has no room for advice.

| Paper | Theorem | File |
|-|-|-|
| Theorem 1.2 | `main_theorem`; for Construction 9.5 by name, `mainExtractor_extracts` and `explicit_mainExtractor` | `Main` |
| Corollary 9.9, and that its error is negligible | `long_output`, `negligible_error` | `LongOutput` |
| Theorem 9.1 | `polylogarithmic_dimension`; for Construction 9.5 by name, `electionExtractor_extracts` and `explicit_electionExtractor` | `Election` |
| The three facts about ρ (7.3, 7.4, 7.5) | `rank_bounds_bias`, `slicing_lowers_rank`, `rank_of_disjoint_forms`, `rank_of_variable` | `Rank` |
| Corollary 7.8 | `correlation_of_copies` | `Rank` |
| The three bounds on ℓ(*R*) in (7.1) | `le_leaves`, `leaves_le_ten_pow`, `leaves_cube_le` | `Formula` |
| Theorem 8.2 | `balanced_on_subspaces`, `degree_of_polynomial` | `Pattern` |
| Inequality (8.3), Corollary 8.3 | `many_copies`, `many_output_bits` | `Pattern/Copies`, `Pattern` |
| Theorem 8.5, and the polynomial at dimension *n*<sup>0.9</sup> for prime *n* | `directional_extractor`, `polynomial_alone`; for the polynomial by name, `rung_directional` and `explicit_rung` | `Directional` |
| Theorem A.1 | `recursive_extractor`; for Construction A.3 by name, `recursiveExtractor_extracts` and `explicit_recursiveExtractor` | `Recursion` |

The error 2<sup>−*k*<sup>Ω(1)</sup></sup> of Corollary 9.9 is stated with the exponent 1/90. "Sufficiently large" means *n* ≥ 2<sup>1000</sup> in Theorems 1.2 and 9.1. Because a machine can carry a table for finitely many lengths, this number has a meaning only in the theorems that name the construction. Theorem A.1 needs no such condition: its range is empty below 2<sup>100000</sup> and nonempty from 2<sup>110000</sup> on. Corollary 9.9 is stated for all *n* past a threshold that it leaves unnamed: with *k* near (log *n*)<sup>100</sup>, its proof needs log *n* itself to exceed 2<sup>90</sup>. The formalization leaves out the introduction's remarks on the sizes below which nothing is covered.

## Reading the proofs

`Rank`, `Pattern`, `Election` and `Recursion` each build their theorems from a few steps, and the details of those steps are in a folder named after the file. `Ladder` gives every fact about the polynomial that the last two need. The two ideas of the paper are two lemmas:

- **One slice is enough:** `Slice.Leads.uncorrelated` in `Pattern/Slices`. A first look is `Rank/Examples`, which treats the circle of Section 2.
- **The source may choose its own seed:** `LowDegreeChoice.close_unif` in `OwnSeed`. The extractor itself takes one page, in `Election/Construction`.

The proofs follow the paper, with these differences.

- Lemma 7.2 quotes Mathlib's Combinatorial Nullstellensatz, Lemma 7.4 adjoins the coordinates of the slice instead of changing coordinates, and Lemma 7.5(ii) uses a projection onto homology instead of Jordan blocks.
- Lemma 6.5(ii) is proved by counting solutions, and part (i) is not needed.
- Lemmas 9.2 and A.2 are both read off from one inequality about the folded Wronskian.
- A short seed is filled up to 8*L* candidates, where the paper pads its image with zeros. The constants in Lemmas 9.7 and 9.8 differ a little.
- Construction A.3 numbers its summands by increasing degree, and each polynomial pads its own input to a prime length.
- Theorem 1.2 uses bins that make the output between a quarter of *k*<sup>1/28</sup> bits and all of it, and Corollary 9.9 uses bins of size *L* ≈ *k*<sup>1/40</sup>; for both, the paper takes the largest bins that fit dimension *k*/10. Theorem 8.5 takes *T* = ⌊6*n*/*k*⌋ + 1.

## Checking them

The project uses Lean 4.34.1 and Mathlib. `project.json` lists the theorems that the checker replays in Lean's kernel against the statements. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py affine-extractors-negligible-error` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
