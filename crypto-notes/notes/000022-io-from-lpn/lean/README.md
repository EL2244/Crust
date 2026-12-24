# Obfuscation from LPN, in Lean

If LPN with polynomially many samples is subexponentially hard at any one noise rate D^(-δ) with 0 < δ < 1, then indistinguishability obfuscation exists:

    def MainTheorem : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℕ,
      (Subexponentially fun D => (lpn D (D ^ C) (D ^ (-δ))).DecisionHard) → ObfuscationExists (AtSize (2 ^ ·))

The same is proved for quantum attackers. The paper's theorems on encryption and on constant noise are proved too, each for the attackers that the paper names. The proofs are in Lean 4.34.1 with Mathlib. They go down to the running times of Turing machines, assume no result from the literature, and import the general construction from the Lean proof of [Three XORs](../../000018-pke-from-three-xors/README.md).

**To know what is proved,** read [Statements.lean](LpnObfuscation/Statements.lean) and [Definitions.lean](LpnObfuscation/Definitions.lean), a page each. They use the shared library's definitions, chiefly `NoisyEquations`, `Obfuscation`, `Encryption` and `Levels` in `Shared/Cryptography/Definitions`, and `PublicKey` in `Shared/Quantum/Definitions`, with the files that these import. [ExactStatements.lean](LpnObfuscation/ExactStatements.lean) has the finer statements of Section 7. Nothing else has to be trusted but Lean and Mathlib. [Sanity.lean](LpnObfuscation/Sanity.lean) tests the definitions. It shows, for example, that attackers break LPN without noise, that the obfuscator serves for circuits of every shape, and that the truth table is correct and secure but too long for the running time.

| Paper | Statement | Theorem |
|:-|:-|:-|
| Theorem 1.1 | `MainTheorem`, `QuantumMainTheorem` | `main_theorem`, `quantum_main_theorem` |
| Encryption from polynomial hardness | `EncryptionTheorem` | `encryption_theorem` |
| Theorem 1.2 | `ConstantRateTheorem` | `constant_rate_theorem` |
| Theorems 7.3 and 7.6 | `LowRate` | `low_rate` |
| Theorem 7.4, Corollary 7.5, Theorem 7.6 | `ConstantRate` | `constant_rate` |

## The proof

Start with [General/Demands.lean](LpnObfuscation/General/Demands.lean), which defines the three things that the obfuscator asks of a hard problem. [Parameters/LowRate.lean](LpnObfuscation/Parameters/LowRate.lean) shows on one page that LPN gives all three. [Conclusions/LowRate.lean](LpnObfuscation/Conclusions/LowRate.lean) and [Main.lean](LpnObfuscation/Main.lean) then put the main theorem together. Attackers may use arbitrary extra gates throughout, so each reduction is proved once for both classical and quantum attackers.

| Paper | File | Theorem |
|:-|:-|:-|
| The LPN matrix, Lemma 9.3 (a) | `Pads/LpnMatrix` | `pair_of_lpn` |
| Low rank at two scales, Lemma 9.2 | `Pads/TwoScales` | `HasPair.two_scales` |
| The walk, Lemma 9.3 (b) | `Pads/Walk`, `Pads/NoiseForRank` | `gap_walk`, `trade_noise_for_rank`, `pair_of_walk` |
| A cipher that encrypts its own key, Section 4 | `Cipher/Encryption` | `LpnHardWith.encrypts_own_key` |
| Shallow decryption, Lemma 10.1 | `Cipher/ShallowDecryption` | `shallow_cipher_of_lpn` |
| Circular security, Lemma 10.2 | `Cipher/CircularSecurity` | `circular_security_of_lpn` |
| The last steps of Lemmas 9.2, 10.1 and 10.2, into the forms of Section 8 | `General/Hypothesis` | `pads_of_two_scales`, `weakPrf_of_shallow_cipher`, `hint_of_circular_security` |
| The parameters, Section 11 | `Parameters/`, `Conclusions/` | `hypothesis_of_low_rate`, `hypothesis_of_constant_rate` |
| Quantum attackers, Section 12 | `Quantum/`, `General/Attackers` | `Attackers.exists_gates` |
| Our forms of Theorem 8.6 and Proposition 8.7 | `General/Assembly`, `Conclusions/FixedSetting` | `Covers.construction`, `Construction.polynomial`, `Construction.subexponential` |

[ThreeXors/Theorems.lean](LpnObfuscation/ThreeXors/Theorems.lean) lists what we take from Three XORs: Proposition 8.1, Theorem 8.6, and the lemma that a solver for the hint problem solves the generalized ones. They are proved there for ordinary circuits. [A command](../../000018-pke-from-three-xors/lean/ThreeXors/Quantum/ExtraGates/Lift.lean) copies their proofs with a parameter for the extra gates. The kernel checks the copy, so the command is not trusted. As in the paper, two facts about quantum attackers also come from Three XORs: extra gates can stand in for them, and a punctured key can answer their decryption queries.

## Where Lean and the paper differ

- Noise rates are real numbers, so they never have to be rounded. Logarithms are rounded down, a circuit is a list of gates (the paper's descriptions express somewhat more) and has at least one input, each map has its own machine, and the size of a quantum circuit counts gates and extra qubits together.
- The constants differ from the paper's, and the lower bounds on them in Section 6 are not formalized. `A` is the same for all attackers. How large `C` has to be may depend on the set of quantum gates, which the paper takes as fixed, and on the kind of advice.
- Circuits can be padded and the parameter of a scheme can be rescaled, so security at size 2^n is equivalent to subexponential security.
- The statements say that an obfuscator exists, and not that it is the one of Three XORs. It is chosen after the kind of attackers (classical, or a set of quantum gates and a kind of advice).
- Conclusions (b) of Definition 7.1 are stated for an obfuscator with a common random string. The paper's families of circuits arise by fixing a good string. In conclusion (d), the obfuscator draws such a string itself.
- Our version of Theorem 8.6 requires the level of the hypothesis to be at most 2^m, so the proof of Theorem 7.4 uses the scale 2x.
- The cipher takes an even number of votes. Its majority is a formula, not a branching program.
- Corollary 7.5 (a) is proved for quantum attackers too.

To check these proofs, run `python3 check.py io-from-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
