# Adaptive coin flipping, in Lean

In every finite coin-flipping protocol for *n* players, 5√(*n* ln(1/ε)) adaptive corruptions force one of the two outcomes with probability 1 − 2ε. The theorem is proved here with exactly the constants stated in the paper. The conjecture of Ben-Or and Linial, and the introduction's statements about majority and the veto, are proved along with it. **Nothing is assumed.**

## What to read

[Definitions](AdaptiveCoinFlipping/Definitions.lean) and [Statements](AdaptiveCoinFlipping/Statements.lean), about 240 lines together. Theorem 1.1 needs only the first section of each. Beyond Mathlib they use only the shared library's finitely supported distributions (`Law`, in `Shared.Probability.Definitions`), which `Law.equivPMF` identifies with Mathlib's probability mass functions of finite support.

The project uses Lean 4.34.1 and Mathlib.

| In the paper | Statement |
|-|-|
| Theorem 1.1 | `MainTheorem` |
| 12√*n* corruptions for 99% | `TwelveRootN` |
| No protocol withstands more than O(√*n*), and majority withstands that many | `BenOrLinialConjecture`, `MajorityWithstands` |
| The best attack on majority, and its limit | `MajorityBestAttack`, `MajorityLimit` |
| Majority needs about 2.3√*n* (here: between 2.3√*n* and 2.4√*n*) | `MajorityNinetyNinePercent` |
| The dependence on ε is correct (here: for every fixed ε ≤ 1/1000) | `DependenceOnEpsilon` |
| The protocol decides which outcome can be forced | `VetoIsOneSided` |
| One corruption breaks an election | `ElectionsFail` |
| The model includes independent private coins, and rounds | `MainTheoremPrivateCoins`, `HonestRound` |

`NoCorruptions`, `CoinsDoNotHelp` and `OrderDoesNotHelp` are further checks on the model. So is `VetoIsOneSided`, which would fail if the adversary could take back a message. [Sanity](AdaptiveCoinFlipping/Sanity.lean) tests the definitions on small examples: a message that no honest player sends is barred even where it would win, the veto withstands zero corruptions but not one, and private coins persist from one message to the next.

## The proof

[Main](AdaptiveCoinFlipping/Main.lean) puts the theorem together from these steps.

| In the paper | Module | Main step |
|-|-|-|
| The value *V*, equation (2.1) | [Value](AdaptiveCoinFlipping/Value.lean) | `value` |
| Case 1 | [Tails](AdaptiveCoinFlipping/Tails.lean) | `canForce_tails` |
| The tilt ρ | [Tilt](AdaptiveCoinFlipping/Tilt.lean) | `exists_steering` |
| The adversary in Case 2, with its top-ups | [Suspicion](AdaptiveCoinFlipping/Suspicion.lean) | `Steering.invariant` |
| The outcome and the number of corruptions in Case 2 | [Heads](AdaptiveCoinFlipping/Heads.lean) | `canForce_heads` |
| Stopping at the allowed number of corruptions | [Attack](AdaptiveCoinFlipping/Attack.lean) | `Attack.canForce` |

[Forcing](AdaptiveCoinFlipping/Forcing.lean) has the rules for building adversaries. [Model](AdaptiveCoinFlipping/Model.lean), [Order](AdaptiveCoinFlipping/Order.lean) and [PrivateCoins](AdaptiveCoinFlipping/PrivateCoins.lean) prove the statements about the model, and [Examples](AdaptiveCoinFlipping/Examples) treats majority and the veto.

## Where the Lean and the paper differ

- The adversary in the statements is deterministic, which makes Theorem 1.1 formally stronger. The proof builds the paper's randomized adversaries and then fixes their coins.
- The tilt shrinks all the ratios *V*(*ha*)/*V*(*h*) instead of capping the largest, and the change of measure (4.1) is made one message at a time.
- Within a round the players speak in a fixed order. The attack needs no control over the order, and by `OrderDoesNotHelp` the limits on attacking majority and the veto also hold for an adversary that chooses it.
- Every distribution has finite support, including that of a player's private coins.
- Sections 2 and 3 preview the proof, and their approximate estimates are not stated. Neither are the results cited from earlier work.

To check these proofs, run `python3 check.py adaptive-coin-flipping-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
