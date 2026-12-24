# A superquadratic lower bound for Frege proofs, in Lean

The paper's theorem is fully proved in Lean 4.34.1 with Mathlib. The constants are the paper's, and nothing is assumed:

```lean
structure Hard (c : ℝ) (A : ℕ → Formula ℕ) : Prop where
  is3DNF : ∀ n, Is3DNF (A n)
  tautology : ∀ n, (A n).Tautology
  explicit : PolyTime A
  shallow : ∀ n, nesting (A n) ≤ Nat.log 2 (A n).size + 4
  small : ∀ᶠ n in atTop, (A n).size ≤ n
  long_proofs : ∀ F : System, ∀ᶠ n : ℕ in atTop, NeedsMoreThan F (A n) ((n : ℝ) ^ c)

def SuperquadraticBound : Prop := ∀ c : ℝ, c < 2 + 1 / 56 → ∃ A, Hard c A
```

A `System` is any finite list of sound rules over 0, 1, ¬, ∧, ∨ and →. `NeedsMoreThan` counts the symbols of dag-like proofs, for every order and parenthesization of the terms. `PolyTime` means that a Turing machine writes the formula from *n* in unary. A system without ∨, such as one over ¬ and →, proves no disjunction as it stands (`not_proof_or`); `fewer_connectives` gives the same bound after ∧ and ∨ are written with other connectives. The two upper bounds that Section 5 sketches are proved too, for every implicationally complete system whose language includes ¬, ∧ and ∨, with all lines in that language.

## What to read

[Statements.lean](Superquadratic/Statements.lean) is one page. Besides Mathlib, Theorem 1.1 uses only [Definitions/Formulas.lean](Superquadratic/Definitions/Formulas.lean) and the shared library's Frege proofs (`Frege`, `Derivation`, `CNF`) and polynomial time (`PolyTime`, `TuringMachine`, `Encoding`). The statements that name the tautologies use the rest of [Definitions](Superquadratic/Definitions), about 330 lines, and the shared `vars`, `subformulas`, `Over` and `System.Complete`.

| Paper | Theorem | What it says |
|-|-|-|
| Theorem 1.1 | `superquadratic_bound`, `family_is_hard` | The statement above; the tautologies of Section 7 are such a sequence |
| Abstract | `explicit_exponent` | κ = 1840 gives the exponent 2.017 |
| Section 6 | `fewer_connectives` | The same bounds hold when the connectives of the tautologies are written with others, such as ¬*p* → *q* for *p* ∨ *q* |
| Lemma 7.2 | `constraints_unsatisfiable` | Every assignment violates a constraint |
| Theorem 7.3 | `exact_bound`, `exact_bound_for_any_encoding` | Every proof has more than *N*²*m*<sup>1/8</sup>*u*<sup>−10</sup> symbols |
| Section 5 | `polynomial_proofs` | There are Frege proofs of polynomial size with a nearly linear number of lines |
| Section 5 | `nearly_linear_extended_proofs` | There are extended Frege proofs of nearly linear size |

[Sanity.lean](Superquadratic/Sanity.lean) shows that the statements have content. There is a complete system that proves the tautologies, and systems over ¬ and →, or over other small sets of connectives, prove the tautologies once they are respelled. `Hard`, `NeedsMoreThan` and `Denies` can fail. (Tables) and the constraints of any one zone can be satisfied together (`zone_satisfiable`). The file also counts the sites for κ = 1840, and gives the example in the footnote of Section 1 a proof with *O*(*k*) lines (`few_lines_under_negations`).

Elsewhere, `eval_siteConstraint`, `eval_tablesConstraint` and `mem_constraints` show that the formulas say what [Definition 7.1 says in words](Superquadratic/Tautologies/Conditions.lean). `ExtendedProof.tautology` shows that the extension rule is sound.

## The proof

Start at [Main.lean](Superquadratic/Main.lean). The two statements of the introduction, `many_nonlocal_lines` and `few_nonlocal_lines`, bound one number from both sides: the mean number of nonlocal lines in a balanced refutation. The first is for refutations of fewer than *N*³ lines, since longer ones are large anyway. The docstrings give the numbers of the paper's lemmas.

| Section | Files | Main step | Where the route differs |
|-|-|-|-|
| 7 | `Parameters`, `Geometry`, `Tautologies`, `PolynomialTime` | `denies_τ`, `polyTime_family` | |
| 8 | `Expressions`, `Balancing` | `balance_proof` (8.2), `refutations_are_large` (8.3, in `Main`) | The proof is continued to a refutation before it is balanced. |
| 9 | `Hiding` | `likeTwoDecoys_decoy`, `likeTwoDecoys_planted`, `likeTwoDecoys_versions` (9.4) | One bijection of the seeds replaces the conditioning. Buckets list their tiles in an arbitrary fixed order. |
| 10 | `Noticing` | `HasDeMorgan.khrapchenko`, `mean_sq_sensitivity_le` (10.5), `pr_notices_both_le` with `noticeSquare_le` (10.6) | Khrapchenko's bound is an induction on the formula. |
| 11 | `LocalLines`, `FewNonlocalLines` | `few_nonlocal_lines` (11.4), `staysFirst_likely` (11.5) | Lemma 11.4 is stated for the mean, and Markov's inequality follows in Section 13. Lemmas 11.4 and 11.5(b) take all seven new indices, and 11.5(a) takes one. |
| 12 | `Messages` | `short_messages` (12.1) | A message has ℓ bits if it takes at most 2<sup>ℓ</sup> values. The sampling bound has other constants. |
| 13 | `Contradiction`, `ManyNonlocalLines` | `many_nonlocal_lines` | |

`Resampling` has two symmetries of independent samples that Sections 10–12 share. `FewerConnectives` has the remark of Section 6, and its `Spelling.proof_of_apply` leads from the respelled formula back to the original in *O*(*n*²) symbols. The upper bounds are in `UpperBounds`. The Frege proof is built first, and the extended one comes from it by naming subformulas, which reverses the paper's order.

## Where Lean and the paper differ

The constraints are those of Definition 7.1. The paper fixes some formulas for them over ¬ and ∧ without writing these out. Here they are written out, with all the connectives and constants, and equal subformulas share a variable in Tseitin's encoding. The running time and the upper bounds are proved for this choice. Theorem 7.3 does not depend on it: `exact_bound_for_any_encoding` holds for every small formula that `Denies` the constraints, `denies_rewritten` shows that they may be written in other ways, and `exact_bound_respelled` gives the bound when their connectives are written with ¬ and ∧.

The classical quadratic bound that the introduction cites, the informal discussion in Sections 2–4, and the remarks of Section 5 on exclusive or and on better exponents are not formalized.

To check these proofs, run `python3 check.py frege-superquadratic-lower-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
