# The Ajtai–Linial coin flip is optimal, in Lean

Every theorem of the paper is proved here with its printed constants: one round of bits, long messages, many rounds, leader election and Byzantine agreement. So are the constructions that show the bounds for coin flipping to be optimal, including that of Ajtai and Linial, which the paper cites, and so is the bound for graph properties. **Nothing is assumed.** The first statement is this:

```lean
def OneRound : Prop :=
  ∀ (n : ℕ) (η : ℝ), 2 ≤ n → 0 < η → η < 1 / 2 → ∀ f : (Fin n → Bool) → Bool,
    ∃ (b : Bool) (Q : Finset (Fin n)), Q.card ≤ 10 ^ 6 / η ^ 4 * (n / logb 2 n ^ 2) ∧
      1 - η ≤ (unif (Fin n → Bool)).pr (CanForce Q f b)
```

## What to read

[Definitions](CoinFlipping/Definitions.lean) and [Statements](CoinFlipping/Statements.lean), about 330 lines together. They import Mathlib and one file of the shared library, `Shared.Probability.Definitions`, which provides finite distributions (`Law` with `pr`, `ex` and `variance`, `unif` and `randomSubset`).

| In the paper | Statement | Proof, and its steps |
|-|-|-|
| Theorem 1.1 | `OneRound` | [OneRound](CoinFlipping/OneRound.lean) |
| Theorems 2.1, 8.1 | `InfluentialTeam`, `TwoSets` | [Teams](CoinFlipping/Teams.lean): 7.1 `exists_tuple_weights`, 8.3 `exists_predictable_list`, 8.4 `Predictable.hypercontractivity`, 8.6 `Coupling.exists_team` and `Coupling.exists_comp`, 8.7 `exists_step` |
| Section 7, end: graph properties | `GraphProperties` | [Graphs](CoinFlipping/Graphs.lean) |
| Theorems 1.2, 9.1 | `LongMessages`, `RandomCoalition` | [LongMessages](CoinFlipping/LongMessages.lean): 9.2 `exists_grid` and `exists_monotone`, 9.3 `exists_team_of_isUpperSet`, `exists_rarely_stuck` |
| Theorem 10.1 | `ManyValues` | [ManyValues](CoinFlipping/ManyValues.lean): 10.2 `low_degree_weight_le`, `sharp_threshold` |
| Theorems 1.3, 1.4 | `ManyRounds`, `CoinNeedsLogStar`, `ElectionNeedsLogStar` | [Rounds](CoinFlipping/Rounds.lean): 10.4 `Force.add`, 10.5 `force_of_le_iterLog` |
| Theorem 11.1 | `AgreementNeedsLogStar` | [Agreement](CoinFlipping/Agreement.lean): `exists_defeating_pattern`, `exists_attack` |
| Equation (2.1) | `AjtaiLinial` | [AjtaiLinial](CoinFlipping/Constructions/AjtaiLinial.lean) |
| Remark 10.6 | `Committees` | [Committees](CoinFlipping/Constructions/Committees.lean) |
| Ω(*n*/log² *n*) for one round of bits; Θ(*n*/(log<sup>(*r*)</sup> *n*)²); log\* *n* rounds suffice | `OneRoundIsOptimal`, `OptimalTolerance`, `LogStarSuffices` | [Optimality](CoinFlipping/Optimality.lean) |
| Section 2.2: what cannot be improved | `ValueCannotBePrescribed`, `SquareRootIsOptimal` | [Tribes](CoinFlipping/Constructions/Tribes.lean) |
| Section 2.2: the nations of tribes | `NationsOfTribes` | [NationsOfTribes](CoinFlipping/Constructions/NationsOfTribes.lean): `exists_fair`, `influence_rule`, and the two attacks `canForce_true` and `canForce_false` |

The folder [Sanity](CoinFlipping/Sanity) tests the models. For one round of bits, the model of Theorem 1.3 is that of Theorem 1.1 (`canForce_ofFunction_iff`). A corrupted player cannot always have itself elected (`nomination_fair`). Players with private coins fit the models (`PrivateCoins.broadcast`, `PrivateCoins.agreement`), and Theorem 11.1 holds for them (`agreement_lower_bound`). Byzantine agreement is possible in more rounds (`PhaseKing.agrees`). Theorem 1.2 applies to [0, 1]ⁿ, and `forceProb` and `logStar` are what they should be.

## Where Lean and the paper differ

In the statements:

- Theorems 1.2, 9.1 and 10.1 hold for arbitrary probability spaces. The constants in Remark 10.6 do not depend on *r*.
- A coalition's strategy is deterministic, where the paper allows a randomized one. This makes the attacks stronger, and costs the protocols nothing (`RandomizedStrategy.prob_le`).
- `LogStarSuffices` is for coin flipping against a small constant fraction, which is what matching the coin-flipping half of Theorem 1.4 requires. The cited protocols for any fraction below 1/2, and for leader election, are not formalized. Neither are the other cited results or the open problems.

In the proofs, the comment at the start of each file says where that file does not follow the paper. The larger departures are these:

- Lemmas have the form in which they are used. In 7.1 the weights add up to at most 1, in 9.3 the messages are identically distributed, in 10.2 the variables take finitely many values, and in 10.4 and 10.5 the probability is a supremum over strategies (`Protocol.isLUB_power`).
- In Theorem 9.1 the parameter *p* moves in finite steps. Theorem 10.1 is proved on a finite grid, with discrete times in place of exponential ones.
- For agreement, we prove a deterministic lower bound for lost messages, where the paper quotes one for crashes.
- The function of Ajtai and Linial is balanced by choosing the number of nations after the random choices are made, so its bias need not be estimated.

To check these proofs, run `python3 check.py ajtai-linial-optimal` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
