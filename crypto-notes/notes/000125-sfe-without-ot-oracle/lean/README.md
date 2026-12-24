# The separations, in Lean

This project proves all the main results of the paper: Theorems 1.1, 1.2, 1.3 and 7.1, and Corollary 9.6. Each theorem holds relative to one fixed oracle, for polynomial-time Turing machines, in both the uniform and the non-uniform model. The project uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. Here is Theorem 1.1.

```lean
def EvaluationWithoutKeyAgreement : Prop :=
  ∀ R : ℕ → ℕ, (∀ κ, 3 ≤ R κ) → Tendsto R atTop atTop →
    ∃ O : Oracle,
      (∀ (a b : ℕ) (f : Fin a → Fin b → ℕ), NoEmbeddedOR f → ∃ P, SecurelyEvaluates O R P f) ∧
      NoOT O ∧ NoKeyAgreement O
```

## What to read

To trust the theorems, read [`Definitions/Model`](EvaluationWithoutOT/Definitions/Model.lean), [`Definitions/Tasks`](EvaluationWithoutOT/Definitions/Tasks.lean) and [`Statements`](EvaluationWithoutOT/Statements.lean), about 370 lines in all. Besides Mathlib, they use four things from the shared library:

- finite distributions, `Law` (`Shared.Probability.Definitions`);
- polynomial time with an oracle, `PolyTimeWith` (`Shared.Complexity.Definitions.Oracle`, and the Turing machines and encodings that it imports);
- `PolyBounded` (`Shared.LinearAlgebra.Definitions.Growth`);
- `Negligible`, which is Mathlib's `SuperpolynomialDecay` (`Shared.Cryptography.Definitions.Levels`).

The statements say only that an oracle exists, so the oracles themselves need not be trusted.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1 | `EvaluationWithoutKeyAgreement` | `Release` |
| Theorem 7.1(a), (b), (c) | `GradualRelease` | `Release` |
| Kushilevitz's table is nontrivial and has no embedded OR | `KushilevitzIsIntermediate` | `Kushilevitz` |
| Theorem 1.2, with its level of security | `FairCoinWithoutOT` | `Coin` |
| Theorem 1.3, with its level of security | `FairCoinWithoutKeyAgreement` | `Coin` |
| The bias o(1/√R) | `BeatsSquareRoot` | `SquareRoot`, `Main` |
| Corollary 9.6 | `NoBlackBoxOTFromOptimalCoin` | `Coin` |
| A test: the OT and key agreement that the theorems rule out exist relative to some other oracle | `OTRelativeToSomeOracle` | `Sanity` |
| A test: the cheaters of Theorem 7.1(c) refute a small bias | `FailStopCheatersCount` | `Sanity/Cheaters` |
| A test: with three rounds the table does give the OT that the theorems rule out, in one of the two models (Section 2.1) | `ThreeRoundsGiveOT` | `Sanity/ThreeRounds` |
| A test: Cleve's bound, so that the bias O(1/R) is optimal | `CleveBound` | `Sanity/Cleve` |

[`Sanity/Examples`](EvaluationWithoutOT/Sanity/Examples.lean) has small protocols that meet the definitions of secure evaluation and coin tossing, and small ones that fail them.

## How the proof goes

Start at [`Main`](EvaluationWithoutOT/Main.lean), then read [`Release`](EvaluationWithoutOT/Release.lean) and [`Coin`](EvaluationWithoutOT/Coin.lean). Each of these two is about 50 lines long. Both separations hinge on a *record*: given a record, the two parties' views are nearly independent. If a party can make one afterwards, there is no OT. If an eavesdropper can, there is no key agreement. If she can keep one growing as the protocol runs, there is no fair coin.

| Paper | Lean | File |
|:-|:-|:-|
| Lemma 5.3: tiles are rectangles | `NoEmbeddedOR.rectangular` | `Release/Tiles` |
| Protocol 7.2 and Lemma 7.3: privacy | `protocol`, `exchange_private`, `hard` | `Release/Protocol`, `Privacy`, `Security` |
| Lemma 7.5: the product property, in one session | `separates` | `Release/Independence` |
| Lemmas 6.4 and 6.5: heavy queries | `ProductProperty.decoupled`, `exists_nothingHeavy` | `Learner/Crossing`, `Process/Heavy` |
| Lemma 7.6 and Theorem 7.4: the eavesdropper | `learner`, `growing_record` | `Learner`, `Release/Independence` |
| Lemmas 5.1 and 6.7, Section 7.4: what records rule out | `Records.attack_transfer`, `attack_agreement`, `attack_coin` | `Attacks` |
| Protocol 8.1 and Proposition 8.2: the coin is fair | `protocol`, `fair` | `Coin/Protocol`, `Fairness` |
| Lemma 8.3: the referee | `pr_sameRecord`, `one_sub_silence_le` | `Dealer/Referee`, `Density` |
| Lemma 9.5: imitating him | `imitatedRecord_law`, `exists_replay` | `Dealer/Replay`, `Hints` |
| Lemma 9.7: recycling the leaks | `reuse` | `Dealer/Reuse` |
| Lemmas 9.1 to 9.3, Sections 9.5 and 9.7: the records | `exists_followable`, `insiderRecords`, `finalRecords` | `Dealer` |
| Propositions 6.10 and 6.12: one oracle | `exists_oracle` | `OneOracle` |

## Where Lean and the paper differ

**The statements are slightly stronger.** The functions R, L and r need not be computable. Theorem 7.1(a) has security κ<sup>r</sup>, which is at least the paper's 2<sup>rB/3</sup>. The honest outputs of our coin tosses are equal and exactly uniform, as the definition of Haitner, Makriyannis and Omri asks. The notion of infinitely-often security that is ruled out is a weaker one. So is the notion of a black-box construction in Corollary 9.6, which lets the construction and the reduction depend on the boxes and asks them to work only for such exact coin tosses. A fully black-box construction is a special case, and Lean has no separate definition of it. That Theorems 1.1 to 1.3 rule out such constructions is the usual consequence of an oracle separation, and is not stated again.

**The oracles are variants of the paper's.** The second table therefore matches steps of the argument, and the paper's lemmas and constants are not checked as printed.

- Tags belong to a pair of secret keys, and one can test whether a public key has a secret key. This gives the two oracles one shape (`Sessions/Oracle`), so that one eavesdropper serves both.
- The tags of the first oracle always have about 4 log κ bits. One-bit tags are not formalized.
- The dealer has a single kind of request, and its referee works by rejection sampling.
- There is no PSPACE oracle. Instead, the oracle itself runs the honest protocols and the attacks, and it stores the advice that a uniform attacker would sample (`OneOracle/Machines`).
- An argument about dense sources finds one good oracle, and stands in for Lemma 6.8. It is not stated that almost every oracle without collisions is good.

**The results that the paper cites are not used.** In particular, Kilian's criterion, the implications for an arbitrary constant number of rounds, and the separations from public-key encryption behind the incomparability in Section 1.3 are not formalized.

To check these proofs, run `python3 check.py sfe-without-ot-oracle` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
