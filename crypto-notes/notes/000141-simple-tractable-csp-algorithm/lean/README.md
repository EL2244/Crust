# The Lean proofs

This folder proves that the paper's algorithm solves every tractable language, at the paper's explicit level and in time *n*<sup>O(*k*)</sup> on a Turing machine, and that every other language is NP-complete. Together these are the dichotomy theorem. It also proves both corollaries. Nothing is assumed: the theorems that the paper cites for these results are proved too, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. It uses Lean 4.34.1 and Mathlib.

```lean
def Dichotomy : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D),
    (Tractable Γ → language (CSP Γ) ∈ P) ∧ (¬ Tractable Γ → CompleteFor NP (CSP Γ))
```

## What to read

[Definitions](TractableCSP/Definitions.lean) has languages, Taylor polymorphisms and the two algorithms, and [Statements](TractableCSP/Statements.lean) has the results. Each is about 100 lines long. Deletions and fixed points are iterated with no bound on the rounds, and both stop (`deletion_stops`, `exists_stage_iff`). Turing machines, codes (with numbers in unary), P and NP come from the files TuringMachine, Encoding, PolyTime and Classes in the shared library's Complexity/Definitions. For Corollary 11.2, also read [RankLogic/Definitions](TractableCSP/RankLogic/Definitions.lean), which defines the logic on Mathlib's first-order structures, and for Section 2.2, [LichterPago/Statements](TractableCSP/LichterPago/Statements.lean).

| Paper | Statement | What it says |
|-|-|-|
| Theorem 1.2 | `MainTheorem` | The algorithm is correct from a level on that depends only on *d* and *r*. |
| Remark 5.3 | `ExplicitLevel` | The paper's formula gives such a level. |
| Section 1.2 | `LevelThreeForBits` | For constraints on three bits, level 3 is enough. |
| Section 1.1 | `RunningTime`, `PolynomialTime` | One machine finds the algorithm's answer, for all languages and levels, in time *n*<sup>O(*k*)</sup>. |
| Theorems 1.2 and 12.1 | `Dichotomy` | With a Taylor polymorphism the problem is in P, and without one it is NP-complete. |
| Section 2.1 | `MistakesCancel` | The linear system is solvable exactly when there is a table whose mistakes cancel. |
| Section 2.2 | `IsTractable`, `FinalCheckFooled`, `NotFooled` | The example after Lichter and Pago fools *k*-consistency with a final check, over any ring and at every level, but the algorithm rejects it at level 4. |
| Corollary 11.1 | `Weakening`, `CohomologicalCorollary` | Cohomological *k*-consistency is correct as well. |
| Corollary 11.2 | `RankLogicCorollary` | Every tractable problem is definable in fixed-point logic with rank. |

[Examples](TractableCSP/Examples.lean) tests the definitions. There, 2-SAT and linear equations are tractable, one-in-three SAT is not, the bound for three bits is 13,152,256, and an instance is solvable exactly when there is a homomorphism of first-order structures. The hypotheses of Theorem 1.2 are needed: level 1 gives a wrong answer on 2-SAT, and every level does on equations modulo *p* if only smaller primes are used (`smaller_primes_fail`), or on a language over two values with no Taylor polymorphism (`taylor_is_needed`). Three more theorems test Corollary 11.2: it covers every finite structure (`structureOf_surjective`), and its logic sees no order on the elements (`Formula.holds_iff_of_isomorphic`) and defines nothing outside P (`Formula.polyDecidable`). [GlobalSections](TractableCSP/GlobalSections.lean) restates Corollary 11.1 in Ó Conghaile's terms, with global sections of formal sums and a weak near-unanimity polymorphism (`sections_decide`).

## The proof

Start with [Main](TractableCSP/Main.lean), [StableFamilies](TractableCSP/StableFamilies.lean) and [Induction](TractableCSP/Induction.lean). A folder named after a file holds that file's details. The shared library provides the Cook–Levin theorem, Gaussian elimination in polynomial time and cubic expanders, all with proofs.

| Section | Files | Steps |
|-|-|-|
| 1 | Deletion, RunningTime | `deletion_stops`, `running_time`, `polynomial_time` |
| 2.1, 2.2 | SumOfRows, LichterPago | `Table.Supported.sum_mem`, `final_check_fooled`, `not_fooled` |
| 2.4 | Examples | `prime_solves_its_powers`, which covers equations modulo 8 in three unknowns each |
| 4 | Tables, StableFamilies, Algorithm | 4.2 `FitTogether.exists_weights`, 4.4 `accepts_iff_exists_family`, `Accepts.exists_stable` and `Stable.accepts`, 4.5 `Stable.extend`, 4.6 `Stable.condition`, 4.7 `Stable.image` |
| 5 | Algebras, Multisorted, Polymorphisms, Languages, Induction | 5.2 `multisorted_theorem`, with the three steps `subdirect_family`, `unary_injective` and `solvable` |
| 6 | TaylorAlgebras | 5.5 `three_cases`, 6.1 `tree_transitive`, 6.2 `full_of_center`, 6.3 `Rigid.exists_hom`, 6.4 `Rigid.affine` |
| 7 | Votes | 5.6 `shrinks_of_absorbing` and `shrinks_of_complete`, 7.1 `restrict_to_absorbing`, 7.2 `choose_absorbing`, 7.3 `SubdirectlyComplete.exists_vote`, 7.4 `restrict_to_fiber` |
| 8 | UnaryPolymorphism | 5.8 `smaller_instance` |
| 9 | PGroups | 9.1 `extends_to_solution`, 9.2 `degree_indicator`, 9.3 `descend` |
| 10 | AffineCase | 5.9 `affine_case`, 10.1 `exists_maltsev`, 10.2 `list_injective`, 10.3 `exists_cyclic`, 10.4 `isPGroup_translations` and `card_le_two_pow` |
| 11 | GlobalSections, RankLogic | `cohomologicalAccepts_iff_sections`, `accepts_definable` |
| 12 | Hardness | 12.1 `np_complete` |
| cited | Siggers, Bits, LichterPago/Tseitin | a Taylor polymorphism of arity 4, Schaefer's classification, and linear systems that *k*-consistency cannot refute |

## Where Lean and the paper differ

- Pseudodistributions are turned into tables at the start, and both moves are made on tables, as in Part I. Lemma 4.2 is proved by counting, not by Möbius inversion.
- Theorem 1.2 is deduced from Remark 5.3, not from the observation that there are finitely many languages. The dichotomy does not use the polymorphism of arity 4.
- Domains are types, and are not renamed to subsets of {1, …, *d*}. Where the paper treats the variables whose domain is *A*, Lean treats all those to which the same term or quotient applies. The constant *M* is replaced by its bound from Remark 5.3.
- The lemma `voting` covers both inductions by votes. In Lemmas 7.1 and 7.2, any *N* variables meet the targets, where the paper has fewer than *n*.
- Nilpotence takes its dual form: a function from a *p*-group to the integers modulo *p* has low degree. The group on a domain consists of all its translations, and contains the paper's group.
- The logic is a fragment of fixed-point logic with rank, without number variables or simultaneous fixed points. This restriction can only strengthen Corollary 11.2.
- A final check is shown to be fooled by particular systems: Tseitin's systems on expanders. In the paper they may be any systems that *k*-consistency cannot refute.
- The reduction from 3-SAT identifies entries of the clauses' tables directly, and has no tables for the variables.

The informal explanations in Sections 2.3 and 3, and the results of other authors that Section 2.4 surveys, are not formalized.

To check these proofs, run `python3 check.py simple-tractable-csp-algorithm` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
