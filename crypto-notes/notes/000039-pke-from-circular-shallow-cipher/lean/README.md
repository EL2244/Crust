# A shallow cipher that can encrypt its own key, in Lean

These files prove the three theorems of the paper and their corollaries, by the paper's arguments, in Lean 4.34.1 with Mathlib. The cipher, the permutation *P* and its inverse have polynomial size.

1. If a shallow cipher in counter mode is subexponentially circular secure, then public-key encryption exists.
2. The same follows with no circular assumption if *P* is shallow and the mixed cipher *P*(*x* ⊕ *k*) + *k*′ is subexponentially pseudorandom.
3. If the key of that cipher is merely hard to find, for *P* of any depth, then some secret-key scheme, given by circuits of polynomial size, safely encrypts affine functions of its own key.

The first two give PKE(β) for every β. That is a scheme for one-bit messages that runs in time polynomial in *t* on a Turing machine, and resists chosen-ciphertext attacks of size 2^((log *t*)^β). This size is above every polynomial when β > 1. No result is assumed. The scheme is that of the companion paper, *Public-Key Encryption from Shallow Block Ciphers*, and is imported with its proof from the project `block-ciphers`. The theorems of Goldreich–Levin, HILL and GGM are proved in the shared library.

## What to read

To trust the theorems, read `OwnKey/Definitions.lean` and `OwnKey/Statements.lean`, about 280 lines. Beyond Mathlib, they rest on about 950 lines of the shared library, under `Shared`:

- `Probability/Definitions`, whose distributions are equivalent to Mathlib's `PMF`s of finite support (`Law.equivPMF`);
- `Encryption`, `Algorithms`, `Attackers`, `Levels` and `Pseudorandomness` in `Cryptography/Definitions`;
- `Bits`, `PolyTime`, `TuringMachine` and `Encoding` in `Complexity/Definitions`;
- a few lines each of `Complexity/Bits/Binary` and `LinearAlgebra/Definitions/Growth`.

The results of Sections 10 and 11 are stated in `OwnKey/Statements/Assumptions.lean`, which also uses `Cryptography/Definitions/Queries` and `Probability/Measure/Definitions`.

To see why they are true, start at `OwnKey/Main.lean`. `CounterMode/OneCoin.lean` and `MixedCipher/Gate.lean` contain the two ideas. The results in bold are stated in the files above, and the others are stated together with their proofs.

| Paper | Lean | File in `OwnKey` |
|-|-|-|
| **Theorem 1.1**, counter mode | `encryption_from_counter_mode` | `Main` |
| **Theorem 1.2**, the mixed cipher | `encryption_from_mixed_cipher` | `Main` |
| **Theorem 1.3**, affine-KDM security | `kdm_from_key_recovery` | `MixedCipher` |
| Example 4.1, the gate on four bits | `toy_garbler`, `toy_evaluator` | `Examples` |
| Fact 7.5, no natural properties | `ShallowPseudorandomFunctionExists.no_natural_properties` | `Scheme/NaturalProperties` |
| Fact 7.7, the public-key scheme | `encryption_from_hint_problem`, `encryption_from_kdm` | `Scheme` |
| Lemma 8.2, a solver finds the key | `samples_reveal_key` | `CounterMode` |
| **Corollary 8.3**, the hash function | `encryption_from_hash_function` | `Main` |
| Lemma 9.1, search to decision | `KeyIsHardToFind.affineKDMSecure` | `MixedCipher/SearchToDecision` |
| **Lemma 9.2**, the AND gate | `carry_gives_and_gate` | `MixedCipher/Gate` |
| Construction 9.3, the secret-key scheme | `Construction.scheme` | `MixedCipher/Construction` |
| Proposition 9.4, its security | `Construction.scheme_is_secure` | `MixedCipher/Reduction` |
| **Corollary 9.5**, *P* of any depth | `encryption_from_key_recovery` | `Main` |
| **Proposition 10.1**, an ideal cipher | `ideal_cipher_is_circular_secure`, `ideal_cipher_is_almost_surely_circular_secure` | `Ideal` |
| **Proposition 10.2**, an ideal *P* | `mixed_cipher_with_ideal_permutation` | `Ideal/MixedCipher` |
| **Section 10**, circuits that depend on *P* | `mixed_cipher_resists_circuits_that_depend_on_P` | `Ideal` |
| **Section 11**, the first attack | `inversion_fails_at_powers_of_two` | `Attacks/Subfield` |
| **Section 11**, the equations of the second | `inversion_is_linear_in_self_dual_basis` | `Attacks/SelfDual` |

## Tests of the definitions

- Each assumed kind of security is possible for functions of unbounded size and depth (`assumptions_hold_without_efficiency`). An attacker can evaluate a small function, so each kind is also shown against circuits with gates for a random one: counter mode and the mixed cipher in Section 10, key recovery in `MixedCipherIsSecureWithGates.key_is_hard_to_find`, and the hash function in `random_function_is_robust`. Security in those games implies ours (`CircularSecureWithGates.circularSecure`, `MixedCipherIsSecureWithGates.pseudorandom`, `CircularCorrelationRobustWithGates.robust`). Whether small, shallow functions are secure is unproved.
- The assumptions can fail. For the original Even–Mansour cipher, counter mode is not circular secure (`evenMansour_is_not_circular_secure`). An easily inverted permutation is not circular correlation robust (`invertible_is_not_robust`). The mixed cipher with inversion is not pseudorandom when *n* is a power of two (Section 11). Since hard key recovery gives a one-way function (`KeyRecoveryIsHard.oneWay`), it cannot come from equivalent keys.
- Our depth is the usual one (`hasDepth_iff_inDepth`), and our pseudorandomness follows from the usual, adaptive one (`mixedCipherIsPseudorandom_of_prp`, `shallowPseudorandomFunctionExists_of_prf`).
- For β > 1, PKE(β) implies the textbook notions (`public_key_encryption_in_the_usual_sense`), and hence one-way functions (`PKE.oneWayFunctionExists`).
- Affine-KDM security covers the individual bits of the key (`encrypts_key_bits`), and it gives a one-way function of polynomial size (`AffineKDMSecure.oneWay`). It fails against circuits that are large enough to try all keys (`keys_can_be_tried`), and a scheme without coins, such as the one-time pad, fails against small ones (`coins_are_needed`).
- The probability spaces of Section 10 exist (`independent_ideal_ciphers`, `independent_ideal_permutations`). So do the self-dual bases of Section 11 (`exists_self_dual_basis`), and Mathlib's notion of them is the paper's (`selfDual_iff`).

## Where Lean and the paper differ

- In Theorem 1.1 any output bit may be the shallow one. In Corollary 9.5 the key of the shallow function need not be uniform.
- An oracle gate of the shared library returns one bit. Where the paper's gates return a ciphertext or a block, we give the attacker correspondingly more of them.
- In Construction 9.3 every gate of the circuit is garbled with one AND gate, so XOR gates are not free.
- Two steps are proved only as far as they are used. Fact 7.5 is proved for Boolean functions. Lemma 9.1 is proved for a scheme that is no larger than the attacker, and it finds the key from Z^O(1) encryptions in place of Z.

These are not formalized, and no theorem uses them: the barrier of Impagliazzo and Rudich and the other related work; the attacks that Section 5 sketches or cites, apart from the one on Even–Mansour and the period of the mixed cipher (in `Examples`); the proposed candidate; and the rank of the equations in Section 11, which is an experiment.

## Checking it

A full check spends most of its time on the companion paper. Adding the argument `symmetric` to the command below gives a much shorter run, which checks Theorem 1.3, the gate and Sections 10 and 11, and imports nothing from that paper.

To check these proofs, run `python3 check.py pke-from-circular-shallow-cipher` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
