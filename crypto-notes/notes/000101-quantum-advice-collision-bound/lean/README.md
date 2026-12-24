# The Lean proofs

This folder proves that the quantum and precomputation speed-ups for Merkle–Damgård collisions only add. It has the paper's theorem with its printed constants, the attack and the upper bound for every cell of Table 1, and the conclusions of Section 1, apart from the remark on *B* = *N*<sup>*o*(1)</sup>, which combines `subpolynomial_loss` with `quantum_attack` and is not stated separately. It uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. Here is the main result, for *S* qubits of advice, *T* quantum queries and messages of up to *T* blocks:

```lean
def GainsOnlyAdd : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ (M S T : ℕ) (A : Adversary (ZMod N) (Fin M) S T),
    A.success (B := T) ≤ (S + T) * T ^ 2 / (N : ℝ) ^ (1 - δ)
```

## What to read

To trust the results, read [`Definitions`](AdviceCollisions/Definitions.lean) and [`Statements`](AdviceCollisions/Statements.lean), about 220 lines together. They rest on Mathlib, and on the shared library's definitions of probability distributions, decision trees, density matrices and quantum query algorithms (`QueryChannel` and `standardOracle`, in `Quantum/Definitions/Queries`). [`Main`](AdviceCollisions/Main.lean) lists every statement with its proof.

Proving the attacks in the same model as the upper bound shows that its adversaries can run Grover's search and use their advice. `Statements` ends with two more tests of the model. [`Sanity`](AdviceCollisions/Sanity.lean) has examples: an adversary can use advice that is held in phases, Theorem 4.2 beats the earlier bound at 4500 bits and needs its limit on the length, and the hypotheses of Proposition 5.2 hold for a nonzero amplitude where its bound is below 1.

Where the paper cites *Fast quantum collision finding needs memory*, the proof imports that paper's Lean. `Definitions` and `Statements` do not depend on it. Proposition 5.2 is a step of the proof and is stated outside them. To read it one also needs `Amplitudes`, and that paper's `Computation` and `QueryState`.

| Paper | Lean | File |
|-|-|-|
| Theorem 4.2 | `explicit_bound` | `Reduction` |
| Corollary 4.3, and the bound of the abstract | `subpolynomial_loss`, `gains_only_add` | `Loss` |
| The known attacks of Section 2 | `quantum_attack`, `classical_attack`, `classical_two_block_attack` | `Attacks/` |
| The known classical bounds, for *T* blocks and for two | `classical_bound`, `classical_two_block_bound` | `ClassicalBounds/` |
| Both resources are no better than one | `one_resource_is_enough` | `Conclusions` |
| Longer messages, of up to *T* blocks, and quantum advice do not help | `two_blocks_and_classical_advice_are_enough` | `Conclusions` |
| Messages of *N*<sup>*γ*</sup> blocks have a higher threshold than *ST*²*B* ≈ *N* | `long_messages_have_a_higher_threshold` | `Conclusions` |
| For *S* = *T* the cost is *N*<sup>1/3</sup> | `cube_root_is_needed`, `cube_root_is_enough` | `Conclusions` |
| Section 4: unlimited length, and up to 4000 bits | `long_messages_collide`, `nothing_new_at_real_sizes` | `Limits` |
| Proposition 5.2 | `norm_mean_le_as_printed` | `Mean/Marks` |

## Where the idea is

Begin at `success_le` in [`Reduction`](AdviceCollisions/Reduction.lean) and `norm_mean_le` in [`Mean`](AdviceCollisions/Mean.lean). Together they assemble the steps of Section 3.

1. The advice gives way to a trace (`shownSuccess_pow_le`), which is a sum of amplitudes of *S* runs in a row (`ex_moment_eq`).
2. One run can be compressed into about *T* qubits beside the advice (Lemma 5.3, `IsBranch.fits`), so all the runs fit in about *S* + *T* (`isAmplitude_runs`, in `Reduction/LittleMemory`).
3. They cannot all succeed without collision number *S*, no matter how their collisions overlap (Lemma 5.4, `card_le_collisionNumber`).
4. With the rate of collisions on a dial, the mean of their amplitude therefore has a zero of order *S* (Lemma 6.15, `isBigO_dialMean`).
5. Little memory bounds that mean on a large circle (Lemma 6.16, `exists_circle`), and Schwarz's lemma does the rest.

## Where Lean and the paper differ

- **Some statements are a little stronger.** Theorem 4.2 holds for any abelian group of chaining values, so also for queries that XOR their answer. Corollary 4.3 includes *S* = 0. The classical advice of the attacks is a fixed string for each function, where the paper would allow a random one.
- **The proof is a variant, so it checks the results and not each printed lemma.** A position that receives several values shows the largest, and there is one kind of blank in place of ⊥ and ⊤. The printed Proposition 5.2, with its law taken from equation (5.1), is derived afterwards.
- **In Section 5,** Step 3 comes first, and the trace is bounded one diagonal entry at a time. Step 2 uses a random bit for each block and Zhandry's lemma on small ranges, which the shared library proves.
- **In Section 6,** the lemmas have other constants. Vectors in Fock space appear only through their inner products, and complex weights are reached by one use of the maximum principle.
- **The known results have explicit logarithms,** which the paper ignores. The attacks lose a factor lg *N* on the advice, and their guarantee stops at a small constant probability. The classical bound for two blocks has a factor lg *N*. The first row of Table 1 is the case *S* = 0, so the quantum upper bound there keeps the factor *N*<sup>*o*(1)</sup>, as the table does.
- **Some results of other papers are quoted only for comparison, and are not formalized:** the earlier bound *ST*³/*N*, the bounds of Agrawal, Ghoshal and Koppula with logarithmic losses, the bound for messages of one block, and Liu's game in which quantum advice helps. Nothing here rests on them. The estimate at the end of Section 2, for Grover's search aimed at chains, is not stated separately; the theorem covers that attack.

To check these proofs, run `python3 check.py quantum-advice-collision-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
