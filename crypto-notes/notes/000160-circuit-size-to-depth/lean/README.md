# Circuits of size *t* have depth about *t*<sup>3/4</sup>, in Lean

All four theorems of the paper are proved in Lean 4.34.1 with Mathlib, with the paper's exponents and logarithms. Nothing is assumed. The time hierarchy theorem for powers of *n*, the reduction from alternating time to QBF and Savitch's recursion are proved along the way.

| Paper | What it says | Lean |
|:-|:-|:-|
| Theorem 1.1 | Size *t* gives formula depth O(*t*<sup>3/4</sup> log² *t*) | `size_to_depth` |
| Theorem 1.2 | DTIME(*t*) ⊆ ATIME(*n* + *t*<sup>3/4</sup> log⁴ *t*) | `alternating_speedup` |
| Theorem 1.3 (a) | DTIME(*n*<sup>4/3−ε</sup>) ⊊ ATIME(*n*) | `alternating_linear_time` |
| Theorem 1.3 (b) | QBF ∉ DTIME(*n*<sup>4/3−ε</sup>) | `qbf_lower_bound` |
| Theorem 10.3 | The speedup and the lower bound for uniform RAMs | `ram_speedup`, `ram_lower_bound` |
| After Definition 10.2 | The lower bound for the word RAM of the textbooks | `word_ram_lower_bound`, `ordinary_word_ram_lower_bound` |

## What to read in order to trust it

[Statements.lean](SizeDepth/Statements.lean) has these statements. [Definitions.lean](SizeDepth/Definitions.lean) defines alternating machines, QBF and the paper's RAMs. Circuits, formulas, Turing machines, DTIME, the coding of data and the textbook word RAM come from `Shared/Complexity/Definitions`, clauses from `Shared/ProofSystems/CNF.lean`, and *n*<sup>o(1)</sup> from `Shared/LinearAlgebra/Definitions/Growth.lean`. All other notions come from Mathlib. Every running time counts the steps of an actual machine.

[Sanity.lean](SizeDepth/Sanity.lean) tests the definitions against known facts.

- Theorem 1.1 also bounds the depth of circuits (`circuit_depth`), and some functions of *n* bits need depth about *n* (`exists_deep_function`).
- The hypotheses of constructibility can be met (`constructible_polynomial`, `ordinary_words`).
- Alternating polynomial time equals PSPACE (`alternating_polynomial_time`).
- A uniform RAM with words of *n* + 1 bits decides any language of PSPACE in constant time, so Theorem 10.3 (b) needs its bound on the word length (`long_words`). The textbook word RAM with words of logarithmic length, and a uniform RAM with words of *n*<sup>o(1)</sup> bits, decide DTIME(*n*<sup>*a*</sup>) in time *n*<sup>*b*</sup> for all *b* > *a* ≥ 1 (`ordinary_word_ram_decides`, `short_words`).
- The code of a quantified formula has the usual length, up to a constant factor (`codeLength_formula`), and this QBF is complete for PSPACE (`qbf_pspace_complete`, in [Completeness.lean](SizeDepth/Completeness.lean)).
- The lower bounds come from evaluating formulas, not from checking their form. Theorems 1.3 (b) and 10.3 (b) hold for every language that is right on closed formulas (`AgreesWithQBF.not_mem_DTIME`, `AgreesWithQBF.not_decides`). QBF has no formula that quantifies a variable twice, and such formulas may as well be allowed (`repeated_quantifiers`).

## How the proof goes

The place to start is [Identity/Step.lean](SizeDepth/Identity/Step.lean), which has the idea: choose the ciphertext first, and work out the pad later.

| Step | Lemmas and equations | Files | Main results |
|:-|:-|:-|:-|
| Polynomials can work on ciphertexts | 5.1, 6.5, 7.1 | `Identity/Packing`, `Identity/Degree` | `IsPolynomial.sum_units`, `DegreeLE.apply_aeval_project` |
| A guess is recycled | (2.2), 6.8 | `Identity/Step` | `recycle_guess`, `Blocks.sum_eliminate`, `Blocks.degree_eliminate` |
| The errors cancel | 6.9, 7.2, 10.4, (out) | `Identity` | `Blocks.value_eq_sum` |
| The field has easy constants | 8.3, (8.1) | `Identity/Field`, `Formula/Constants` | `Packing.exists_explicit` |
| The formula is right and shallow | 6.1, 6.4, 7.3, 7.5, 7.6 | `Formula` and its folder | `recycled_decides`, `cost_recycled_le` |
| The same formula is uniform | 8.5 | `Uniform/Formula`, `Uniform/Recursion` | `uniform_recycled`, `Definable.recursion` |
| A uniform formula is a short game | 8.5 | `Alternating/Walk`, `Alternating/Game` | `Uniform.game` |
| Memory is looked up, not stored | (10.2), 10.5 | `Speedup/Memory` | `Computation.IsShallow.speedup` |
| A game is an instance of QBF | 9.2 | `LowerBound/Reduction` | `reduces_to_qbf` |

Two notions run through the proof. `Expr.cost` measures the longest path of a formula, which bounds both its depth and the length of its game. `Definable` says that uniform formulas of a given cost decide a statement. The files `Depth`, `Speedup` and `LowerBound`, and those in `RAM`, put the steps together.

## Where Lean and the paper differ

- The formula of Theorem 1.1 has AND and OR gates and negated variables, where the paper's has XOR and AND. This changes the depth by a constant factor.
- Circuits, Turing machines and RAMs share one kind of block polynomial, modelled on Section 10.3. It guesses all that a block computes and checks each step, where the paper guesses what the block reads.
- The table above pairs the steps of the two proofs. The parameters of Lemma 6.1 are chosen more coarsely, and the bounds of Lemmas 7.6 and 8.5 are proved for these, in terms of `Expr.cost`.
- A tape is treated as a memory, and the instance of QBF checks a tape by a universal quantifier over its cells. So the circuits of Pippenger and Fischer (Lemma 8.2) are not needed, and are not formalized.
- Lemma 9.2 is proved with time *f* · polylog *f*, which also bounds the length of the instance. The paper names the powers of the logarithm.
- The lower bound for RAMs composes the formulas for the reduction and for the RAM, where the paper runs the reduction on a RAM. It repeats the speedup until a coarse diagonalization applies, so the hierarchy theorem for alternating time (Lemma 10.6) is not needed, and is not formalized.
- The textbook word RAM has a fixed list of the usual operations and gets one input bit in a word, and a uniform RAM simulates it with words of O(*w* + log *n*) bits. Uniform RAMs may have any operations in polynomial space, as in the paper.
- Example 2.1 and the remarks on an index tape and on clauses of three literals are not formalized.

To check these proofs, run `python3 check.py circuit-size-to-depth` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
