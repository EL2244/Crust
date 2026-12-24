# The Lean proof

This folder proves both theorems of [the paper](../fhe-from-sparse-lpn.pdf): sparse LPN gives leveled fully homomorphic encryption, and its subexponential hardness gives subexponential security. The proof covers every $k \ge 3$ and every rational $0 < \mu < 1$, at the paper's number of samples and noise rate. The four algorithms are polynomial-time Turing machines with fair coins, and attackers are circuits. Nothing is assumed but the hardness of sparse LPN.

## What to read

[`Definitions.lean`](Homomorphic/Definitions.lean) and [`Statements.lean`](Homomorphic/Statements.lean) have about 170 lines together. They use Mathlib, and the shared library's definitions of finite probability (`Probability/Definitions`), of circuits and polynomial time (`Bits`, `Netlist`, `Encoding`, `TuringMachine` and `PolyTime` in `Complexity/Definitions`) and of security (`Levels`, `Attackers`, `Algorithms`, `Encryption` and `NoisyEquations` in `Cryptography/Definitions`). Nothing else has to be trusted.

| Paper | Statement | Proved in |
|-|-|-|
| Theorem 3.1, with the sizes of keys and ciphertexts | `MainTheorem` | `MainTheorem.lean` |
| Its reduction, which assumes nothing: correctness, and security at $n$ from hardness in the dimensions $n$ to $n^3$ | `Reduction` | `MainTheorem.lean` |
| The case $k = 3$, $\mu = 0.2$ | `RunningExample` | `MainTheorem.lean` |
| Theorem 10.1 | `SubexponentialTheorem` | `Subexponential.lean` |
| Anyone can make a vector sparser (Lemma 6.2 and Corollary 6.4) | `WeightReduction` | `Paths/WeightReduction.lean` |
| Remark 5.2, the decision problem | `DecisionSuffices` | `Decision.lean` |

`Reduction` relates the sizes to the dimension of the problem, which an asymptotic theorem alone does not, since a security parameter can be rescaled. `assumption_of_decision` checks that Remark 5.2 applies at the parameters of Theorem 3.1. Like Theorem 10.1, `SubexponentialTheorem` covers every $\mu < \nu < 1$, but its hypothesis is plausible only for $\nu < (1+\mu)/2$, and for odd $k$ a known algorithm refutes it near $\nu = 1$ (Section 10).

[`Sanity.lean`](Homomorphic/Sanity.lean) tests the definitions:

- The definitions of hardness can be met, at the noise rate $1/2$. Without noise they fail: Gaussian elimination then finds the secret from the $2\lfloor n^b\rfloor$ samples of Theorem 3.1. With $n^{k+1}$ samples, Definition 5.1 also fails, at any noise rate that tends to 0.
- At the parameters of Theorem 3.1 a large enough circuit recovers the secret, so the assumption is about computation.
- Every circuit has a depth, and circuits of depth 1 can have any number of gates.
- An evaluation that ignores the circuit or the ciphertexts is not correct, and a scheme that a small circuit decrypts with the public key is not secure.
- Every scheme is compact in the sense of Definition 5.3, the scheme of Theorem 10.1 meets that definition, and the conclusion implies ordinary public-key encryption.

Section 4, on attacks, is heuristic and is not formalized. Nor is the estimate of how large $n$ must be.

## The proof

| Paper | File | Name |
|-|-|-|
| Construction 6.1, Lemma 6.2 | `Paths/Rule` | `pathRule`, `pathRule_lowers` |
| Lemma 6.3 | `Paths/Success` | `pr_not_alwaysSucceeds_le` |
| Corollary 6.4 | `Paths/WeightReduction` | `paths_succeed` |
| Constructions 7.2 and 7.3 | `Tables/Table` | `table`, `combine` |
| Lemma 7.4 | `Tables/Errors` | `pr_combine_errs_le` |
| Construction 8.1, Lemma 8.2 | `Gate/Gate`, `Gate/Errors` | `sparseGate`, `pr_gate_errs_le` |
| Construction 8.3 | `Voting/Scheme` | `leveled` |
| Proposition 8.4 | `Voting/Correctness` | `Errs.correct`, `Errs.evaluates` |
| Counting the sixteen logarithms | `Parameters/Estimates`, `MainTheorem` | `errs`, `logarithmic` |
| Lemma 9.1 | `Security/Prediction` | `exists_position`, `exists_size_secretOfPredictor` |
| Lemma 9.2, the XOR lemma | shared library | `Unpredictable.xor` |
| Proposition 9.3 | `Security/Hiding` | `tables_hide` |
| Lemma 9.4 | `Security/Sender` | `close_withCopy` |
| Proposition 9.5 | `Gate/Hiding`, `Voting/Security` | `sparseGate_hides`, `Hides.leveled` |
| Running times, the circuit $W$, Remark 7.5 | `Efficiency/` | `IsEfficient.leveled`, `exists_voter`, `exists_implements` |
| Proof of Theorem 3.1 | `Construction`, `Sizes` | `correct`, `secure`, `hasSizes` |

`Voting/` carries out von Neumann's argument for any unreliable encrypted gate, without using sparse LPN.

## How it differs from the paper

In the statements, the attacker on sparse LPN receives rows as full vectors rather than as lists of positions, and the size of any attacker counts only its gates. Encryption and evaluation are told $n$ and $d$, and decryption is told $n$. Theorem 10.1 is a little stronger, since it allows depths and circuits of subexponential size.

The statements say that a scheme exists, as the theorems do. The one that the proof builds (`exists_construction`) is the paper's, up to these details:

- The circuit $W$ receives the truth table of the gate as four more inputs.
- Evaluation recomputes every wire at every level, instead of arranging the circuit in layers.
- A block of a light ciphertext may have weight exactly $\ell$, and if the path rule fails the vector is cut to that weight.
- The number $L$ is larger by 2, and $I$ and the $M$ of Theorem 10.1 are rounded differently.

The lemmas of Sections 7 to 9 are stated as the proof needs them. Lemmas 7.4 and 9.2 and Propositions 8.4, 9.3 and 9.5 have slightly different bounds. Lemma 8.2 gives the sum (8.5), whose order is worked out only for a whole copy of $W$. Proposition 9.3 compares two fixed messages, at a noise rate that is a power of two.

## Checking it

To check these proofs, run `python3 check.py fhe-from-sparse-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
