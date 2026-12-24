# Recognizing equivalent codes is as hard as finding the equivalence, in Lean

Both reductions of the paper are proved here, with the printed circuit sizes and success probabilities. Nothing is assumed.
The project uses Lean 4.34.1, Mathlib and our shared library.

## What to read

[Definitions.lean](SearchToDecision/Definitions.lean) defines monomial maps, the search and decision problems, and the three
assumptions. [Statements.lean](SearchToDecision/Statements.lean) has the eight statements below. The two files take up four pages.
They depend on Mathlib and on the shared definitions of [linear codes](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Codes/Defs.lean), [probability distributions](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean), [Boolean circuits](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean), [circuits with an oracle](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Cryptography/Definitions/Attackers.lean) and [faithful encodings](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Bits/Basic.lean).

| Paper | Statement | Proved in |
|-|-|-|
| The theorem of the title, at the same rate | `RecognizingIsAsHardAsFinding` | Main |
| Theorem 1.2, and its last sentence | `PolynomialLoss`, `PolynomialLossIsBlackBox` | Main |
| Corollary 1.3 | `SameAssumption` | Main |
| Theorem 2.1, and its form with a subroutine | `ShortReduction`, `ShortReductionIsBlackBox` | Short/Theorems |
| Section 2.3, when q is about n | `PolynomialForLargeFields` | Short/Theorems |
| Lemma 5.1 | `AveragingOverSubcodes` | Short/AllSubspaces |

[Sanity.lean](SearchToDecision/Sanity.lean) tests the definitions. A code has exactly one echelon form, and a monomial map is
determined by its bits. Large circuits do solve and distinguish, so there are subroutines for the reductions to call, while a
subroutine without advantage is no help. A distinguisher that reads only one code, or has no gates, has no advantage, and a solver
that ignores the second code fails. Coins do not help. Strong hardness of search is one-wayness, and the decision assumption is
computational indistinguishability, both in the usual sense.
[Sanity/Example.lean](SearchToDecision/Sanity/Example.lean) evaluates the results over the field of LESS.

## The proof

Short/Reduction is the short reduction, built from the test of a pair of columns (Short/ColumnTest) and the average over subcodes
(Short/Subcodes). For the long one, start with [WeakSolver.lean](SearchToDecision/WeakSolver.lean) and
[LongReduction.lean](SearchToDecision/LongReduction.lean), which put the four steps together.

Two conventions keep the constants out of sight. Costs count operations, each a call of the distinguisher or a step of linear algebra
(Circuits/Machine). And `∀ᶠ X in hard F A` means "for all large N, unless there is a weak solver" (Invariants/Setting).

| Paper | Lean | Folder |
|-|-|-|
| Step 1, Lemmas 7.2 to 7.4: a distinguisher gives an invariant | `solver_or_invariant`, `variance_columnMean_le`, `amplify_variance` | FirstInvariant |
| Step 2, Lemmas 8.1 and 7.1: labels and linear algebra | `large_rigid`, `finds_of_shortlists`, `no_common_invariant`, `sq_mean_shortened_mul_le`, `finds_by_guessing` | Labels |
| Step 3, Lemma 9.2: a fragile invariant can be counted | `no_noticeable_invariant` | Counting |
| Step 4, Lemma 10.1: amplifying the success | `Machine.Finds.amplify` | Solvers |
| Lemma 11.1, without the converse in (i): the Gowers norm | `pow_four_le_gowers`, `gowers_le_add_const`, `gowers_surjective`, `gowers_injective_le`, `localGowers_unit_mul`, `localGowers_mul_unit`, `subtracted_localGowers_le` | Analysis, Uniformity |
| Lemma 11.2: large Fourier coefficients give labels | `concentration`, `gowers_uniformity` | Uniformity |
| Lemmas 11.3 to 11.5: uniformity fails near a rare stable set | `large_values_escape`, `not_uniform_near_rare_set`, `sym_is_small` | RareSets |
| Lemmas 11.8 to 11.11: cancellation over the columns | `shear_left`, `domination`, `smallGiven_largeSum`, `mean_formNorm_le` | Cancellation |
| Lemmas 11.6, 11.7 and 11.12: one round | `two_outcomes`, `stable_of_not_uniform`, `stable_of_large_norm` | Rounds, LargeNorm |
| Lemma 9.1: every invariant is fragile | `all_fragile` | Rounds |

## How it differs from the paper

The rate may be any real number between 0 and 1. The constants may depend on how field elements are written as bits. A solver
outputs a monomial map even when it fails, which costs only polynomially many gates (`solvable_of_any_output`). "Uses the
distinguisher only as a subroutine" is stated for an arbitrary function in its place. A call counts as one gate, and the circuit
that makes the calls may depend on the function. In that form of Theorem 2.1, the same exponent works for all fields, with `n + q + len F` as the base. The claim of Section 2.3 for `q ≤ 2n` follows when elements have at most `n` bits (`short_reduction_one_exponent`).
Lemma 5.1 is stated for every real function, and so without its last inequality. Of Section 4 only the success probabilities are
formalized, and Remark 11.13 is not.

The lemmas of Sections 7 to 11 keep their roles, but are proved in the forms that the argument needs, and not with the printed
constants. The main changes remove repetition. One column test serves both reductions. One count, that of Lemma 11.12, also serves
Step 3. Lemma 7.1 comes from Lemma 8.1(a), as a circuit of polynomial cost with success probability `2^(-O(N))` on one code in eight. In place
of the claim on automorphisms in Lemma 8.1(a), seven codes in eight are shown to be rigid (Labels/Rigid).
Besides, Lemma 11.9 is in a dual form, and Lemmas 11.3 and 11.10 have shorter proofs.
The opening comment of each file describes its route.

To check these proofs, run `python3 check.py code-equivalence-search-to-decision` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
