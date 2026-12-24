# The Lean proofs

This folder proves that polynomially many queries break every random-oracle scheme with a classical public key, and that no such scheme has a fully black-box construction from one-way functions. The exponents are the paper's. It uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms. The two results of Section 6.2 are imported, with their proofs, from the project of the paper on the Aaronson–Ambainis conjecture. Here is Theorem 1.1:

```lean
def MainTheorem : Prop :=
  ∃ C : ℝ, ∀ (X Y : Register) [AddCommGroup Y] (M : KEM X Y) (S n : ℕ) (δ : ℝ),
    1 ≤ S → 1 ≤ n → M.HasSize S n → 0 < δ → δ ≤ 1 →
    ∃ eve : M.Eavesdropper,
      (∀ pk, (eve pk).queries ≤ C * n ^ 480 * (S + logb 2 (1 / δ)) ^ 84 / δ ^ 406) ∧
      M.completeness - δ ≤ M.success eve
```

The bounds O(*n*⁵⁶⁴) and O(*n*¹¹) on the front page are the case *S* = *n* of Theorems 1.1 and 12.1.

## What to read

For Theorem 1.1, read [`Definitions/KEM.lean`](NoQuantumKEM/Definitions/KEM.lean), which has about 90 lines. For everything else, read the rest of [`Definitions`](NoQuantumKEM/Definitions) and [`Statements.lean`](NoQuantumKEM/Statements.lean), about 440 lines more. They rest on Mathlib and on short files of definitions in the shared library: `Probability/Definitions`, `Quantum/Definitions/{States, Mixed, Queries}`, `Cryptography/Definitions/Queries` (classical oracle algorithms), `Cryptography/Definitions/Levels` (negligible functions) and `LinearAlgebra/Definitions/Growth` (polynomial bounds).

[`Sanity.lean`](NoQuantumKEM/Sanity.lean) lists the tests of the definitions. For example, Theorem 1.1 is false without its hypothesis on the keys, every oracle circuit is an algorithm or a reduction of the model, and a bit that is hidden behind the Goldreich–Levin predicate has a security reduction in both models, for all functions and all adversaries.

## Where each result is proved

| Paper | Lean | File |
|-|-|-|
| Theorem 1.1, equation (10.1) | `main_theorem`, `query_count` | `Attack` |
| Inequality (6.1) | `norm_state_sub_le` | `Background/Weights` |
| Proposition 6.2, Theorem 6.3 | `concentration`, `IsAcceptance.simulation` | `Background/AaronsonAmbainis` |
| Proposition 7.1 | `walk` | `Walk` |
| Lemmas 7.2 and 7.3 | `exists_threshold`, `IsTest.stable_eigenvector` | `Walk/Threshold`, `Walk/Stable` |
| Variants of Lemmas 7.4 and 7.5 | `traceDist_move_le`, `IsTest.exists_measurement` | `Walk/Alternation`, `Walk/Measure` |
| An approximate form of inequality (7.1) | `Moves.equilibrium`, for the moves of `IsTest.nonempty_moves` | `Walk/Equilibrium`, `Walk/Approximate` |
| Lemma 8.1 | `AreQueryWeights.exists_blocks` | `Blocks` |
| Lemma 9.1 | `KEM.HasSize.revealsAtMost`, `KEM.HasSize.shortKey` | `Keys` |
| Inequality (9.2) | `RevealsAtMost.pr_le` | `Reading/Information` |
| Variants of Lemmas 9.2 and 9.3 | `exists_light`, `exists_reading` | `Reading/Heavy`, `Reading` |
| Remark 10.1 | `gentle_eavesdropper` | `Gentle` |
| The remark after Definition 11.1 | `Encryption.exists_repeated` | `BlackBox/Repetition` |
| Corollary 11.2(a) | `no_encryption_from_random_oracle`, `classical_attack_on_classical_ciphertexts` | `Encryption` |
| The end of the proof of Corollary 11.2(a) | `classical_eavesdropper` | `ClassicalMessages` |
| Corollary 11.2(b), its proof, and the sentence after it | `no_black_box_construction`, `oracle_separation`, `no_rewinding_construction` | `BlackBox` |
| Theorem 12.1 | `classical_keys` | `ClassicalKeys` |

The walk itself is in `Walk/Metropolis`, `Walk/Rounds` and `Walk/Equilibrium`. The three steps of the attack are put together in `Attack/RealOracle`.

## Where Lean and the paper differ

- The oracle's values lie in any finite abelian group. All registers are finite.
- Section 11 bounds the sizes of circuits. Lean bounds only numbers of queries and some lengths, and asks for correctness 1/2 + 1/poly in place of 2/3. This admits more schemes and more reductions, so it strengthens the results. Corollary 11.2(a) is stated in the form given at the end of its proof: the adversary guesses the plaintext as often as it is decrypted, up to any inverse polynomial. The remark after Definition 11.1 is proved for adversaries that are query algorithms, and is used only for these.
- An adversary that can be rewound is any unitary with a workspace of qubits, and its reduction may depend on their number. `oracle_separation` states what the proof of Corollary 11.2(b) shows about a random permutation, with a positive fraction of the permutations and the advantage 1/poly, where the paper has 1/16 for both. As in the paper, each inverter fails for almost every permutation, and no single permutation is shown to defeat them all. The facts about random permutations that Section 11 cites are proved, by the polynomial method.
- Proposition 7.1 does not need 1/ε to be an integer. This proposition, like the results of Sections 6.2 and 8, has no partial table; the attack builds the table into the scheme.
- The lemmas are proved in the forms that the Lean proof uses, and each file explains the change. The walk goes on after a failed repair, and one induction carries its errors, so Lemma 7.4 and inequality (7.1) become bounds on a trace distance. Repeating the test replaces phase estimation, so Lemma 7.5 has another number of queries and another error bound, for unnormalized inputs below the identity. A gambler's winnings replace relative entropy, so Eve's trees are always shallow and usually leave no heavy point. In their depth, the term for heavy queries has an extra factor 4*S*/δ².
- The worked examples and heuristic counts of Part I, and the results of other authors quoted in Section 5, are not formalized.

To check these proofs, run `python3 check.py pke-from-ro-needs-quantum-key` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
