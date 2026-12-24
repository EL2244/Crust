# Public-key encryption from code equivalence, in Lean

This project proves Theorem 1.1 of the paper in full. For any primes *p* = Ω((*n* / log *n*)²) whose binary digits can be computed
in polynomial time, the paper's scheme runs in polynomial time on Turing machines and decrypts correctly, and **it is IND-CPA secure
if and only if code equivalence is hard for uniform self-dual codes.** Messages have any length, and the secret is a permutation or
a signed permutation. Attackers and solvers are classical or quantum, with or without classical advice. A quantum attacker keeps
its quantum state while it waits for the challenge.

The project uses Lean 4.34.1 and Mathlib. Nothing is assumed. The rigidity theorem, the samplers and the running time of every reduction are proved from the axioms `propext`, `Classical.choice` and `Quot.sound` alone.

## What to read

Paths are relative to [EquivalenceEncryption](EquivalenceEncryption).

- **To know what is claimed,** read the four files of `Definitions/` (`Problem`, `Scheme`, `Security`, `Reductions`) and
  `Statements.lean`, about 590 lines in all. They rest on Mathlib, and on the shared library's definitions of finite probability,
  linear codes, the reduced echelon basis, encryption, Turing machines and quantum circuits.
- **To see why it is true,** start at `Main.lean`. The files `Rigidity`, `Security` and `Equivalence` each put one part of the
  argument together in a page or two, and the folders hold the details. The central idea is in `Security/Overwriting`.

| In the paper | In `Statements.lean` |
|-|-|
| Theorems 1.1 and 9.6 | `SecurityEqualsHardness`, `EveryImplementationWorks` |
| Section 3.1: the small relations, and the recipe for a noisy table | `SmallRelationsAreMultiples`, `OnlyTheSecretSumSurvives` |
| Lemma 8.1, the noise | `NoiseIsBandLimited` |
| Proposition 8.4, correctness | `AnySolutionDecrypts` |
| Lemma 8.5, sampling | `NoiseAndCodesCanBeSampled` |
| Theorem 9.2, rigidity | `MostCodesAreRigid` |
| Lemmas 9.3 and 9.4 | `OverwritingCells`, `DiagonalSymmetriesAreScalar` |
| Theorem 9.5, the reduction | `AttackerGivesSolver`, `ChallengesCanBeSampled` |
| Section 9.4, the size of a ciphertext | `SizeOfACiphertext` |
| Proposition 9.7, the threshold *B*⁴ | `SmallPrimesHaveNoRigidCodes` |
| Proposition 9.8, monomial maps | `ReductionsAmongTheProblems`, `AnyHardProblemSuffices` |

The remaining statements test the definitions.

- *Parameters.* For any positive integer *c*, suitable primes exist between *cn*² and 2*cn*², and with such primes the *B* of Theorem 9.6 is an allowed noise parameter.
- *The problem.* It can be solved with unlimited time, but not by guessing, and it has rigid instances.
- *The four models.* Each includes every probabilistic polynomial-time algorithm. No model can write 2ᵏ in unary, and there is a Boolean function that none of them can compute.
- *Attackers.* Every quantum attacker is covered. An attacker can choose its messages by any efficient algorithm, and if it measures
  nothing before the challenge, its two circuits act as one. A secure scheme hides a bit from every efficient algorithm.
- *Schemes.* Sending the message in the clear is insecure, and sending only its length is secure but incorrect. Hardness for
  classical solvers with advice gives public-key encryption in the shared library's sense, against Boolean circuits.

## Where the Lean and the paper differ

- The schemes are numbered by *k*, and the length of the codes is *n* = 4*k*. Correctness is also proved for messages that depend on the keys.
- Quantum circuits use the gates NOT, CNOT, Toffoli, Hadamard and T.
- All running times are strict. Where the paper samples exactly in expected polynomial time, Lean samples to within 2⁻ʲ in time
  polynomial in *j*, and accounts for the error. An implementation may err by 4⁻ⁿ in the key and in each bit of the message. The
  paper's implementation has a smaller error.
- The count of 128*n* tables for *p* ≥ 2²³*n*² is stated for the *B* of Theorem 9.6, where the paper takes ⌈√(10*n*)⌉.
- Rigidity is defined for every code, so Lemma 9.4 and `SmallRelationsAreMultiples` do not ask that the code be self-dual. The
  latter gives a multiple of the secret modulo *p*, where the paper says an integer multiple.
- In Theorem 9.5, ε is rational, the number *t* of tables is arbitrary, as in Section 3.2, and the binary search tests the digits of
  a column all at once. The number of runs is the paper's.
- One reduction serves for the three of Proposition 9.8. Square roots are found by the Berlekamp–Rabin method.
- `Rigidity/` follows Section 10 lemma by lemma and reaches the same final bound. Lemmas 10.2 to 10.7 are stated with their proofs. A conjugacy class is named by its Weyr characteristic and an eigenvalue by its minimal polynomial, so the field is
  never extended. Lemma 10.5 is proved with twice the printed bound, and Lemma 10.7 is stated for the dot product and *p* ≥ 8.
- Section 5, on how hard the problem appears to be, and the remarks on lattice algorithms and chosen ciphertexts are not formalized.
  Neither is the remark in Section 9.4 that decryption needs *B*² = Ω(*n* / log *n*).

## How to check

To check these proofs, run `python3 check.py pke-from-code-equivalence` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
