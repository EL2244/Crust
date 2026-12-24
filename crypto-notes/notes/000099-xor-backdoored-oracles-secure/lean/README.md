# The XOR of two backdoored random oracles is a secure hash function, in Lean

Both theorems of the paper are proved with the printed constants, together with the security results that follow from them. Nothing is assumed. The project uses Lean 4.34.1 and Mathlib.

## What to read

[Definitions](BackdooredHashes/Definitions.lean) has the model: two tables, backdoors that answer any question, bits received, the real and ideal worlds, and games. [Statements](BackdooredHashes/Statements.lean) has the results. Besides Mathlib, they use the shared library's `Law` (a distribution with finite support), `QueryAlg` (a decision tree), `Simulator`, `PolyBounded` and `Negligible` (Mathlib's `SuperpolynomialDecay`). Nothing else needs to be trusted.

| Paper | Statement | Proof |
|:-|:-|:-|
| Theorem 1.1: n⁶/ε⁴ queries, advantage 30ε | `XorIsIndifferentiable` | `Main` |
| Corollaries 9.1 and 9.2: security carries over | `GamesTransfer`, `SecurityTransfers` | `Games.Composition`, `Games.Negligible` |
| The three properties | `XorIsOneWay`, `XorIsPseudorandom`, `XorIsCollisionResistant` | `Games.Properties` |
| Theorem 1.2: the error cannot be negligible | `EverySimulatorIsCaught`, `ErrorIsNotNegligible` | `LowerBound.Consequences` |
| Proposition 10.1: the halving attack | `HalvingAttack` | `LowerBound.Halving` |
| Remark 10.2: Ω(q²/ε) queries are needed | `QuadraticLowerBound` | `LowerBound.Consequences` |
| Section 1.2: iterated hashes are broken | `IterationIsBroken` | `Iteration` |

Each theorem has the name of its statement in lower case, as in `xor_is_indifferentiable`. [Sanity](BackdooredHashes/Sanity.lean) tests the model. One short backdoor answer breaks either hash alone, an attacker who receives a whole table inverts the XOR, finds its collisions when it shrinks and recognizes its values when it stretches, and an attacker can relay any conversation between the backdoors. A simulator that reads all of the oracle is never caught, and if the XOR is replaced by one shrinking hash, no simulator with few queries passes. The collision game with κ-bit outputs is secure with a random oracle, as Corollary 9.2 requires. A game about the parity of the whole table, which evaluates the hash too often, is secure with a random oracle but is broken with backdoors. Both shrinking and stretching hashes meet the conditions of the theorems.

## The proof of Theorem 1.1

`OneBit` reduces to one-bit answers. [Simulator](BackdooredHashes/Simulator.lean) is the paper's erasing simulator, with its η, θ and T, except that it carries on where the paper's would abort, and reads the oracle even where it then erases a bit. `Information` has Definition 5.1 and Lemma 5.2, including the martingale (`extrinsic_martingale`) and `area_theorem`, and the two special forms of Lemma 5.3 that the proof uses (`deficiency_le_sum_extrinsic`, `divergence_reveal`).

Sections 7 and 8 of the paper compare the probabilities of whole transcripts. Here the same ideas are written as potentials, and [Analysis.Comparison](BackdooredHashes/Analysis/Comparison.lean) proves one inequality by induction from the end of the experiment. So Propositions 6.1 and 6.2 and Lemmas 5.3 and 8.2–8.5 do not appear as printed, and these take their place:

| Idea | Paper | Lean |
|:-|:-|:-|
| Few positions are fixed | Section 7 | `Analysis.Risk` |
| The two worlds, step by step | Lemma 8.2 | `Analysis.Fixing`, `Analysis.Real`, `Analysis.Ideal` |
| The product βⱼ(X) βⱼ(Y) bounds the cost of the chain reaction | Section 2.4, Lemma 8.3 | `Round.Product` |
| Reprogramming is hard to spot | Lemmas 5.3 and 8.4 | `Round.Reprogramming`, `Round.Answer` |
| A round costs little, whichever backdoor is asked | Section 8.3 | `loss_round` in `Round.Potential` |
| A small bias costs only its square | Lemma 8.5 | `Analysis.Bend` |

## Where the statements differ from the paper

- The paper claims the three properties whenever a random oracle of the same size has them. In Lean the condition is stated exactly (1/N negligible for pseudorandomness, 2⁻ᵐ for collision resistance, and both for one-wayness), and the proofs there include the random-oracle bounds. `conditions_are_needed` has the generic attacks that make these conditions necessary when m ≥ 1 and N ≥ 2.
- The asymptotic security results allow any security parameter, and not only log N.
- All coins are tossed at the start and take finitely many values. `simulator_with_any_coins` and `distinguisher_with_any_coins` extend Theorem 1.1 and the lower bounds to coins from any probability space.
- Corollaries 9.1 and 9.2 have a weaker hypothesis: they bound an attacker's bits only in the executions that can occur.
- `IterationIsBroken` spells out that a message block is longer than the chaining value, and allows any padding that is appended to both messages.

The remarks on 256-bit hashes, short code and computational assumptions are informal, and have no Lean statements.

To check these proofs, run `python3 check.py xor-backdoored-oracles-secure` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
