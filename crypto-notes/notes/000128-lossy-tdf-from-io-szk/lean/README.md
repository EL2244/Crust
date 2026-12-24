# Lossy trapdoor functions from obfuscation and worst-case hardness, in Lean

All the paper's main results are proved end to end, in Lean 4.34.1 with Mathlib. Given perfectly correct obfuscation and one-way functions, both subexponentially secure, the obvious construction is a lossy trapdoor function if and only if SZK is hard in the worst case, at every large instance size. The same hardness then gives average-case hardness, collision-resistant hashing and, against quantum attackers, one-shot signatures. Honest algorithms are polynomial-time Turing machines with fair coins, or quantum circuits that such machines write. The security obtained is against circuits of polynomial size.

Nothing is assumed beyond the hypotheses of the theorems. The published results that these proofs use are proved too, here or in the shared library: permutable permutations from one-way functions (Shmueli and Zhandry), generators from one-way functions (also against quantum attackers), puncturable pseudorandom functions, and polarization and completeness for SZK.

## What to read
`Definitions`, `Construction` and `Statements` in `LossyFunctions/`, 320 lines in total, and `OneShot/Definitions` and `OneShot/Statements` for the signatures, another 150 lines. They use Mathlib and the shared definitions of probability, circuits, polynomial time, obfuscation, SZK and quantum circuits. The two files named `Sanity` test the definitions.

| Paper | Lean | File |
|-|-|-|
| **Theorem 1.1** | `main`; its objects exist by `parameters_exist`, `exists_compiled`, `permutable_family_exists` and `perfectObfuscationExists_iff` | Main, Permutable, Sanity |
| **Theorem 6.5** | `six_equivalent_statements` | Main |
| **Worst case to average case** | `worst_case_to_average_case` | Main |
| **No lossy function unless SZK is hard** | `hardness_is_necessary` | Cycle/Necessity |
| **Theorem 4.1,** and hashing from SZK | `hashing` | Hashing/Main |
| **Corollary 4.2** | `one_shot_signatures`, `any_lossy_function_suffices` | OneShot/Main |
| **Theorem 11.1** | `search_problems` | Search/Main |
| Figure 1, the sort | `small_halfSorted`, `near_sortedRows` | Sorting/Sort |
| Lemmas 7.2 and 7.3 | `blind_scrambled`, `near_of_blank_rows` | Sorting/ |
| Theorem 7.4, Proposition 7.5 | `regular_passes_for_key` (from `Blind.near_of_regular`), `keeping_alike` | Sorting/ |
| Lemmas 8.1 and 8.2, Theorem 8.3 | `IsPermutable.blindToNames`, `near_of_close_count`, `near_of_close_rows` | Sorting/, Counts/ |
| Proposition 9.1 | `clawProgram_confuses` (from `modes_alike`) | Cycle/Security, Meter/ClawFree |
| Lemmas 9.2 to 9.5 | `halves_similar`, `exists_test`, `onCoins_close`, `IsSamplerTest.mixture` | Meter/ |
| Theorem 9.7, Lemmas 9.8 and 9.9 | `IsWeighting.close`, `.sort`, `.few`, `.many` | Meter/ |
| Lemma 11.2 | `near_of_nestedRegular` | Sorting/Pairs |

For the proof, start at `Main`, which follows the paper's cycle of implications. The two long ones are written in an asymptotic notation that hides the constants (`Hybrids/Scales`, `Errors` and `Observers`), in which an attacker on an obfuscated program is a function of the truth table. Then read `Sorting/Sort` and `Meter/Layers`.

## Where Lean and the paper differ
**Statements.** SZK is the honest-verifier class; `SZKHard_iff` shows that it is hard exactly when Statistical Difference is. The size of an instance is the length of its code. A public key is a string with a public evaluation algorithm, where the paper has a circuit. A trapdoor inverts every injective key, with no negligible exceptions. The obfuscator's security parameter is the padded size of the program. A key has k ≥ (n + 2)^d bits and a program is padded to size at least k^d, for an exponent d that depends on the primitives and is left unspecified. Theorems 1.1 and 11.1 are proved for every family with the properties listed in Section 6.3, and Theorem 1.1 for any efficiently computable number of kept bits from n^ε to n − 1. The hash function shortens its input by one bit. The lemmas of Sections 7 to 11 are asymptotic, and do not have the paper's explicit errors. Lemma 7.2 is stated for one swap, and `Near.chain` adds up exponentially many. For obfuscated programs, Theorem 7.4 has N = 2n and a circuit with n output bits, and Proposition 9.1 has N = (n + 2)² and puts the bit b in front of x. The results on signatures are the only ones stated against quantum attackers, although the hybrid arguments are proved for both kinds of attacker at once. These results hold for every set of gates that contains NOT, CNOT, Toffoli and Hadamard; with the standard gates, the attackers include those of quantum polynomial time (`secure_against_qpt`).

**Proofs.**
- The permutable family follows Shmueli and Zhandry's idea, with a sampler and a layout of keys of its own. Their theorem that their own family has the listed properties is not proved again.
- The signatures are a variant of their scheme, and its security is proved directly from the claw-free function. So Lean confirms Corollary 4.2, but not the paper's substitution into their proof.
- In Section 9, a weight is the least of several uniform times, the halves come from the pseudorandom function, and Lemma 9.9 uses only pairwise independence. Lemmas 9.2 to 9.9 are stated for this meter.
- In Section 11, the second circuit of a pair is evaluated and not obfuscated, and a union bound over coordinates replaces the random matrix.

To check these proofs, run `python3 check.py lossy-tdf-from-io-szk` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
