# Formal proofs

This project proves, in Lean 4.34.1 with Mathlib, that the paper's assumption gives public-key encryption, and that the assumption is false at low noise. The scheme runs in polynomial time on Turing machines with fair coins, and its attackers are Boolean circuits. The only hypotheses are the hardness assumptions that the theorems themselves name. The results of the notes on Tanner codes and on dual distance are imported with their proofs.

| Paper | Statement | File with the proof |
|:-|:-|:-|
| **Theorem 1.3** | `EncryptionFromAssumption` | `Encryption` |
| **Corollary 1.4** | `EncryptionFromExpanders` | `Encryption` |
| Remark 4.4 | `EncryptionFromLinearExpanders` | `LinearExpanders` |
| The lists have O(N) equations, and expand | `LinearlyManyEquations`, `ListsExpand` | `Lists` |
| The constants at noise rate 1/2 | `ConstantsAtOneHalf` | `Parameters` |
| Lemma 3.2 | `CorankOfSums`, `CorankOfUniform` | `RankTest` |
| Proposition 3.3 | `BlocksWithMultipliers` | `Blocks` |
| Lemma 4.1 | `TriplesExpand` | `Hexagon` |
| Proposition 4.3 | `DecryptionWorks`, `WeakSecurity` | `Scheme/Decryption`, `Scheme/Security` |
| Expansion leaves no short dependence | `FewEquationsAreIndependent` | `Attacks/Independence` |
| With all coefficients 1, the problem is easy | `EasyWithAllOnes` | `Attacks/AllOnes` |
| Theorem 5.1 | `LowNoiseTest` | `Attacks/LowNoise` |
| Up to about 1/27, the assumption and Construction 4.2 fail | `FalseAtLowNoise`, `SchemeBrokenAtLowNoise` | `Attacks/AssumptionFalse`, `Attacks/SchemeBroken` |
| Below 1/12, some expanders are easy | `EasyExpandersAtLowNoise` | `Attacks/Plane` |

Each statement is proved by the theorem with the same name in lower case, such as `encryption_from_assumption`. The check replays the proofs in the kernel and allows only the three standard axioms. Its group `other-expanders` has Remark 4.4 and the attack below 1/12, the two results that use note 000037 on dual distance, and its group `main` has the rest.

## What to read

To trust the results of the introduction, read `LinearLength/Definitions.lean` and `LinearLength/Statements.lean`, about five pages together. Construction 4.2 is in `Definitions/Scheme.lean`, and the remaining statements are in `Statements/Sections.lean`. These files take the hypergraph H(q, s, m) from `Tanner/Definitions.lean`, which belongs to note 000203 on Tanner codes. They take encryption, circuits, Turing machines, linear codes and finite probability from the shared library. Everything else, including the finite fields and the linear algebra, is Mathlib's.

`Sanity.lean` tests the definitions. For example, it shows that no trivial attacker refutes the assumption: on the scheme's lists, circuits whose size is a small enough power of N have no advantage at all. Without noise, Gaussian elimination recognizes the equations once there are twice as many as unknowns. Advice does not make Remark 4.4 cheap: it cannot hold the secret key, and a scheme with advice still gives two nearly disjoint distributions that circuits of polynomial size can sample but not tell apart.

To see the argument, start from `Encryption.lean`. The step in which the key turns the coefficients into ones is at the top of `Scheme/Decryption/OneBlock.lean`, and `Scheme/Algorithms.lean` shows that Construction 4.2 runs in polynomial time.

## Where the Lean differs from the paper

- Encryption is of one bit. Theorem 5.1 is stated for a Turing machine, but its applications and the test for coefficients of 1 are stated for circuits, as the assumption is.
- The fifteen field elements that define the hypergraph (Section 4.3; `Directions`) may include zero. This weakens the assumption, which is about one choice of them, and strengthens the attacks, which are about every choice.
- Sampling with fair coins causes errors that the paper ignores, and these are proved harmless.
- In Remark 4.4, the algorithms with advice are circuits. Its proof does not need the cited hypergraphs to have fifteen parts, and splits each unknown into fifteen instead.
- A few steps are proved differently or with different constants. For instance, at security parameter k the message is masked by the XOR of 8k bits, and the proof of Theorem 5.1 needs (n − 1)ε ≥ log q + 4 instead of nε ≥ 2 log q.

The arguments that Sections 5 and 6 offer only as dimension counts are not formalized. These include the subexponential attack of Section 5.3, which the introduction mentions. Also left out are the remarks on random triples, the simplified scheme of Section 2, and the bound δ < 10⁻⁶.

To check these proofs, run `python3 check.py pke-from-linearly-many-equations` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
