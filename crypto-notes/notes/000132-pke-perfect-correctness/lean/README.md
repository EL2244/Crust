# Perfect correctness from subexponential security

All of the paper's theorems are proved, with running times and with nothing assumed beyond their own hypotheses. The
published results that the paper cites are either proved, here or in the shared library, or avoided.

To trust the result, read three short files in `PerfectCorrectness/`: `Definitions`, `Statements` and, for the oracle,
`Relativized`. Besides Mathlib, they use the shared library's probability distributions, schemes, Turing machines and circuits
(the `Definitions` of `Shared/Probability`, `Shared/Cryptography`, `Shared/Cryptography/ExtraGates` and `Shared/Complexity`).

| Paper | Statement | Proved in |
|-|-|-|
| The title | `SubexponentialSecuritySuffices` | `Main` |
| Theorem 4.3 | `SuperHalfExponentialSecuritySuffices` | `Main` |
| Theorem 4.4 | `CircuitLowerBoundSuffices` | `Main` |
| Corollary 4.5 | `ExponentialOneWayFunctionSuffices` | `Main` |
| Theorem 5.1 | `LessSecurityFailsRelativeToAnOracle` | `Oracle` |
| Its consequence in Section 6 | `PolynomialSecurityFailsRelativeToAnOracle` | `Threshold` |
| Proposition 8.7 | `OneMoreMessageSuffices` | `OneMoreMessage` |

## The argument

The idea is in three files: `Commitment` (two openings would make a small circuit), `Hardness/Miniature` (the hard
function is an attack) and `OneKey` (one key for all the copies). They meet in `Parameters`.

| Paper | Lean | File |
|-|-|-|
| Example 3.1 | `at_most_seven_fail` | `Sanity/AffineExample` |
| Fact 7.6 | the library's reductions, which apply by `SuperHalfExponential.isStandard` | `Hardness/SizeBounds` |
| Lemma 8.1 | `hasCirc_of_two_openings`, `pseudorandom_maskedTable` | `Commitment`, `MaskedTable` |
| Lemma 8.4, with seed length `O(ℓ²/log t + log t)` | `seedExtending_generator`, `seedLength_le`, `ptime_generator` | `Generator` |
| Lemma 8.5 | `SeedExtending.few_bad` | `OneKey` |
| Proposition 8.6 | `exists_safeCoins`, then the majority of the copies (`byMajority`, `tied`) | `OneKey`, then `Encryption`, `KeyAgreement`, `Obfuscation` |
| The equivalence after Proposition 8.7 | `perfectKeyAgreement_iff` | `Equivalence` |
| Lemma 9.1, its two growth bounds | `pow_le_afterLoss`, `two_pow_le_twice` | `Hardness/SizeBounds` |
| Lemma 9.2, at one length | `bruteForce_hard` | `Hardness/Miniature` |
| Lemma 10.1 | `exists_base` | `Oracle/Base` |
| Lemma 10.2, with `θ > 0` and the bound `2 ^ m` | `exists_frequently_small` | `Oracle/Gaps` |
| Lemma 10.5 | `exists_spoiling_oracle` | `Oracle/Stages` |

`Sanity/` tests the definitions. The function `afterLoss`, written with Mathlib's integer roots, is the paper's formula for
`s_c` (`afterLoss_eq_floor`). There are size bounds on both sides of the threshold, and half-exponential bounds are below
it. At polynomial and at subexponential security, the library's usual notions of encryption and key agreement imply the
hypotheses, and so does its notion of obfuscation; the conclusions imply the usual notions. Commitments and faulty encryption, encapsulation or key agreement each imply a one-way function, so none comes for free. Obfuscation with a pseudorandom generator gives encryption.

Relative to any oracle, circuits of polynomial size compute what machines compute in polynomial time
(`Oracle.Efficient.hasCircWith`). Some oracle has all four primitives that part (b) of Theorem 5.1 rules out, with
encryption secure up to size `2 ^ n` (`exists_oracle_with_perfect_primitives`); the proof takes the oracle of that
theorem without its gaps and changes. With an
oracle that says nothing, the relativized machines and circuits are the ordinary ones. For this oracle, faulty encryption above the threshold gives commitments, perfect encryption and perfect key agreement (`above_the_threshold`, in `Threshold`). Below the threshold, Theorem 5.1 refutes these same implications. The same file answers the question of Lombardi and
Schaeffer in Section 6 for subexponentially secure schemes (`FaultyKeyAgreementIn.commitmentExists`).

## Where the Lean differs from the paper

**Statements.**
- "Every scheme can be transformed" is stated as: if a faulty scheme exists, then a perfect one exists, for plaintexts or
  keys of any polynomial length. The perfect scheme is correct at every security parameter.
- The number of messages is bounded by a function `μ` of the security parameter. That parameter can be rescaled, so the
  bound matters when `μ` is constant or grows more slowly than every power of `n`.
- As in the paper, a faulty key agreement must hide the key of the party who speaks last.
- An obfuscator takes circuits padded to `n` inputs and `n` gates, and writes a string that a public algorithm evaluates. The faulty one handles a single output, while the perfect one handles `n` outputs.
- Relative to the oracle, plaintexts and keys are single bits.

**Proofs.** The lemmas in the second table play the paper's roles, but are not always its exact statements.
- Fact 8.3 (Sudan, Trevisan and Vadhan) is not used. Lemma 8.4 is proved from a low-degree encoding and the hard-core
  lemma, by taking XORs at pairwise independent inputs inside the Nisan–Wigderson generator.
- Encryption and key agreement are each repaired directly, without interactive encryption protocols. The costs in
  Proposition 8.6 are shown to be polynomial in `n`, without the explicit bound `Q`.
- The miniature is a generator that adds one bit, in place of the first values of the pseudorandom function.
- The oracle has an ideal key exchange in place of trapdoor permutations, and a table of hints in place of PSPACE. Each
  primitive in Theorem 5.1(b) is attacked directly, without first being made into a commitment.

**Not formalized** are the paper's side remarks. The most substantial is that the proof of Theorem 4.3 holds relative to
every oracle (Sections 5 and 9.1). Others are the cost of the method in terms of the old security parameter, and its loss of
subexponential security (Sections 1 and 9.1); that the error 1/4 can be replaced by `1/2 - 1/poly(n)` (Section 4); and
the comparisons with earlier work (Sections 2.4 and 6).

To check these proofs, run `python3 check.py pke-perfect-correctness` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
