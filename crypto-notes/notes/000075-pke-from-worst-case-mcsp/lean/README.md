# Public keys from worst-case circuit minimization, in Lean

If no circuit of size N^(1+δ) tells the truth tables of functions with cn gates from those that need more than N^δ, then public-key encryption exists:

    def EncryptionFromMinimization : Prop :=
      ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∃ E : PolyTimeScheme,
        ∀ c δ : ℝ, 0 < c → 0 < δ → SecureUnder E γ fun n => MinimizationIsHard n (c * n) δ

The proof is complete, down to the running time of the scheme, and assumes nothing from the literature. It uses Lean 4.34.1 and Mathlib. The minimax theorem, the XOR lemma, boosting, isolation and the evaluation of circuits in nearly square-root space all come with their proofs.

**To know what is proved,** read [Definitions.lean](CircuitMinimization/Definitions.lean) and [Statements.lean](CircuitMinimization/Statements.lean). Besides Mathlib, they use these definitions:

- From the shared library: distributions (`Probability/Definitions`), circuits and Turing machines (`Bits`, `PolyTime`, `Encoding` and `TuringMachine` in `Complexity/Definitions`), and encryption (`Encryption`, `Algorithms`, `Attackers` and `Levels` in `Cryptography/Definitions`).
- For the statements on learning only: learners (`BlockCiphers/Standard/Learning`), from the library block-ciphers, which several of our papers share.
- For Proposition 10.1 only: [sums of products of lookups](CircuitMinimization/Definitions/Lookups.lean).

[Examples.lean](CircuitMinimization/Examples.lean) tests the definitions. For instance, exhaustive search solves the gap problem, and for δ < 1 no circuit of size N/4 does.

**To see why it is true,** start at [Main.lean](CircuitMinimization/Main.lean). The first nine rows below are the statements, and the others are steps. From Lemma 9.3 on, the steps are written in the vocabulary of the project pke-from-three-xors, on which they build, with the lookup generators of pke-from-dnf-learning-hardness. [Translation.lean](CircuitMinimization/Translation.lean) leads back to the definitions above, so that vocabulary need not be trusted.

| In the paper | In Lean | File |
|:-|:-|:-|
| Theorem 1.1 | `encryption_from_minimization`, `encryption_against_every_polynomial` | Main |
| Theorem 1.1 length by length (Remark 12.3) | `encryption_at_each_length` | Main |
| The assumption makes learning hard | `minimization_makes_learning_hard` | Main |
| The dichotomy | `learning_or_encryption` | Main |
| Theorems 12.4 and 12.5 | `encryption_from_weak_prf`, `encryption_from_no_natural_proofs` | Main |
| Corollary 12.6 | `encryption_beyond_linear_size` | Main |
| Theorem 12.2 | `encryption_from_learning` | Count |
| Proposition 10.1 | `circuits_are_short_sums` | Main, Identity |
| A refutation gives natural proofs (Section 6) | `refutation_gives_natural_proofs` | NaturalProofs |
| Lemma 9.2 | `Learnable.boost` | Learning/Boosting |
| Lemma 9.3, the minimax theorem | `xor_lemma`, `minimax` | Labels/XorLemma, Labels/Minimax |
| Lemma 9.4 | `pseudorandom_labels` | Labels |
| Theorem 10.3, Lemma 10.4 | `wires_are_short_sum`, `exists_even_placement` | Identity/Wires, Identity/Placement |
| Lemma 10.6 | `lookup_generator` | Lookups |
| Theorem 11.3 | `hints_compute_sums` | Sums |
| Lemmas 11.4 and 11.5 | `evaluation_in_small_space`, `learnable_of_easy_sums` | Hints/Evaluation, Hints/Counting |
| Proposition 11.6 | `hints_are_hard` | Hints |
| Theorem 12.1 | `the_scheme` | Scheme |
| Theorem A.5 | `eng` | project pke-from-three-xors, for a variant with other constants |
| Lemma A.7, Theorem A.8 | `shallow_of_generator`, `pads_of_generator` | project pke-from-dnf-learning-hardness: Encryption/Shallow, Encryption/Pads, ManyKeys |
| Lemma A.9 | `identities_for_few_lookups` | project pke-from-dnf-learning-hardness: Identity |

## Differences from the paper

The exponents γ and ε may be real. The condition c > δ is dropped. For c ≤ δ the assumption fails at all large n, because a circuit with cn gates reads at most cn + 1 variables and a test for this solves the problem. The assumption rules out learners of size 2^(δn/18), whereas Lemma 9.2 gives every exponent below δ. Corollary 12.6 has the hardness of learning as a fourth assumption. In Theorem 12.2 and Proposition 10.1 the constant c is an integer. Proposition 10.1 omits the bound s ≤ v, which the formal proof does not use. The size of the constants (Remark 12.3), the comparison with the natural properties of Razborov and Rudich (before Theorem 12.5) and the other comments of Section 6 are not formalized.

Correct decryption is part of T-CCA security, as it is in the paper, so it is claimed for the same parameters t. The statements assert that a scheme exists but do not say which one; the proof constructs it in [Scheme.lean](CircuitMinimization/Scheme.lean). The fact that a single scheme works for all c and δ matters in the two statements at a single length, `encryption_at_each_length` and `encryption_from_learning`. In the asymptotic statements it follows already from having a scheme for each c and δ, by a case distinction.

The steps have other constants, and some take another form or route:

- Boosting runs the learner once per round. Its cost is polynomial in the size of the learner, whereas Lemma 9.2 is linear. Theorem 12.5 uses it directly.
- The key of a lookup generator is simply its list of pointers.
- Theorem 11.3 needs branching programs only for the first λ⁴ outputs of the generator. Its proof is reorganized so that the two-outcome ciphertexts do not enter the recursion. It uses the shares and some lemmas on solvers from the library block-ciphers.
- In Theorem 12.1 the parameters are already chosen as functions of t, and the conditions have to hold on a whole range of scales.

To check these proofs, run `python3 check.py pke-from-worst-case-mcsp` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
