# No black-box key agreement from garbled circuits, in Lean

All the theorems of the paper are proved here, in Lean 4.34.1 with Mathlib, from Lean's three standard axioms. Nothing is assumed.

| Paper | Statement | What it says |
|:-|:-|:-|
| Theorems 1.1, 7.3 | `NoKeyAgreementFromGarbling` | Key agreement has no fully black-box construction from a one-way function and garbling, even if circuits may garble and evaluate. |
| Theorems 4.1, 7.3 | `NoKeyAgreementFromBlindGarbling` | The same holds for blind garbling of circuits that do not evaluate. |
| Theorem 5.3 | `AttackOnRejectingOracle` | With the rejecting oracle, Eve breaks every protocol at cost O(*n*<sup>7</sup>). |
| Theorem 5.4 | `AttackOnBlindOracle` | With the blind oracle, she does so at cost O(*n*<sup>835</sup>). |

## What to read

These four are in [Statements](Garbling/Statements.lean). To trust the first two, read 220 lines of definitions: [Basic](Garbling/Definitions/Basic.lean), [BlackBox](Garbling/Definitions/BlackBox.lean) (Definition 7.2) and [Scheme](Garbling/Definitions/Scheme.lean) (Definition 7.1). The ideal oracle matters only for the last two, and is in [Oracle](Garbling/Definitions/Oracle.lean) (Definitions 5.1, 5.2) and [Attack](Garbling/Definitions/Attack.lean). Beneath them are the shared library's finite distributions (`Law`, which it shows to be Mathlib's `PMF` with finite support), decision trees (`QueryAlg`) and protocols (`OracleProtocol`). The oracle's random table is Mathlib's infinite product measure.

The separations say that a type is empty, so we have tested the definitions from both sides.

- [Corollaries](Garbling/Corollaries/Statements.lean) derives the more familiar statements: that there is no construction whose keys look random or cannot be predicted, none from the garbling of Garg et al., and none from a one-way function alone.
- [Sanity](Garbling/Sanity) shows that public-key encryption does give a `Construction`, whose reduction needs its eavesdropper, and that the garbled cipher of Example 2.1 is among the protocols. Ordinary circuits form a `Language`, each security game catches a bad scheme, and where there is no construction each attacker of polynomial cost fails against some correct implementation. It also shows that the oracle and its table behave as they should, and that Eve fails if she asks no queries.

## The proof

Start at [Main](Garbling/Main.lean). Each of the three parts opens with a guide: [Rejecting](Garbling/Rejecting/Main.lean) (Section 6), [Separation](Garbling/Separation/Main.lean) (Section 7) and [Blind](Garbling/Blind/Main.lean) (Appendix A). The postponed turn is a case of `Board.task`, in [Actions](Garbling/Rejecting/Actions.lean).

| Paper | Lean |
|:-|:-|
| Lemma 6.1 | `Rejecting.Board.credit_perform`, `Rejecting.sum_hits_le` |
| Lemma 6.2 | `Rejecting.State.Sound.product`, `Rejecting.State.Sound.nearly_independent`, `Rejecting.State.Sound.plain_light` |
| Lemma 6.3 | `Rejecting.pr_bad_le` |
| Lemma 6.4 | `Rejecting.Truthful.run_carryOut` |
| Lemma 7.4 (the garbling is secure, even against Reveal) | `Separation.secure_against_reveal` |
| Lemma 7.5 | `Separation.attack_on_fixed_table` |
| The four steps of Appendix A.2, with their analysis in A.3 to A.5 | `Blind.message`, `Blind.decouple`, `Blind.program`, `Blind.close` |
| Appendix A.6 | `Blind.broken_of_requests` |

## Where Lean and the paper differ

**In the statements.**

- Only the length of calls is counted, so the constructions that we rule out may be non-uniform and may compute without limit. The theorems hold for every way of reading strings as circuits, whether or not it has the constant functions.
- The separations assert that for some output lengths, no construction exists. The proof uses labels of κ + 1 bits, κ coins for the simulator, and garbled circuits of length quadratic in the description and linear in κ (`Separation.lengths`).
- `Query.length` leaves out the kind of a query, the type of its circuit and the garbled input of an evaluation. It is at most the paper's length, and within a constant factor of it.
- When two circuits have the same garbling, the paper's oracle takes the lexicographically first. Ours makes a fixed choice. The proof uses only that this choice picks one of the candidates and depends on nothing but them (`first_eq_none`, `of_first_eq_some`, `first_congr`), and so the same proof works for the choice that the paper makes.

**In the proofs.** Sections 6 and 7 are followed lemma by lemma, with other constants (the runs of circuits are allowed to double the cost, where the paper has 4/3). The opening comment of a file says where its argument differs. The blind attack has the steps and potentials of Appendix A and meets the same bound, but it is organized as a backward induction, with fewer rules and [other parameters](Garbling/Blind/Parameters.lean). So Lean confirms Theorem 5.4, but not the lemmas of the appendix as they are printed.

**Left out** is that the classical attack misses Examples 2.1 and 2.2, which are illustrations. Problem 4.2 is open.

To check these proofs, run `python3 check.py no-key-agreement-from-garbling` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
