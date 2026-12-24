# eKEM in Lean

This project proves that eKEM is correct and secure, with the paper's exponents. If code equivalence with a fifth of the
coordinates fixed takes a quantum computer 2^350 steps, then eKEM has 128 bits of chosen-ciphertext security in the quantum
random-oracle model, over 2^32 keys and challenges. For classical computers 2^262 steps suffice. As in the paper, algorithms
may have advice and have no quantum random-access memory. The scheme is that of Section 7.3 with the encodings and hash inputs
of Section 7.4, and the reduction is a program whose steps are all counted. The only hypothesis is Assumption 4.1. Steps are
counted differently from the paper, in a way that mostly makes the assumption stronger, as described below.

## What to read

To trust the result, read [Statements](EKEM/Statements.lean) and the eight files in [Definitions](EKEM/Definitions):
`Strings`, `Programs` and `Security` for the machine and the game, `Codes` and `Assumption` for the problem, and `Scheme`,
`Encodings` and `KEM` for eKEM. Fields, matrices, subspaces, dimensions and permutations are Mathlib's. Finite probability
laws, dual codes and quantum gates come from the shared library. The project uses Lean 4.34.1 and Mathlib.

To see why it is true, start at [Security](EKEM/Security.lean). An attacker gives a test on four codes
([ChosenCiphertexts](EKEM/ChosenCiphertexts.lean)), and such a test finds the mask ([FourCodes](EKEM/FourCodes.lean)). The
steps are counted apart from the mathematics, in `Straight` (linear algebra without jumps), `Machine` (putting programs
together and running the attacker) and `Costs`.

| Paper | Lean |
|-|-|
| Theorem 4.2 | **`QuantumSecurity`**, **`ClassicalSecurity`** |
| Theorem 11.2; the exponent 370 after it | **`GeneralBound`**; `quantum_security_unit` |
| Theorem 10.1, failure below 2^-370 | **`Correctness`** |
| 27 MB and 10 MB | **`Sizes`** |
| Section 7.3: the three algorithms are programs | **`Efficiency`** |
| Lemma 7.2, with the equality for the spaces of a ciphertext; Lemma 9.1(a) | `regular_iff`, `Regular.compl`, `join_orthogonal`, `FirstObject.mem_Vperp`; `exists_isometry_of_same_part` |
| The bound of Lemma 10.2; Proposition 10.3 | `pr_le_matrixCode`; `pr_fails`, `pr_aborts` |
| Proposition 12.1 | `rarely_accepts` |
| Lemmas 12.2, 12.3 and 12.4 | `Flag.variance_grow_le`, `resampling_concentrates`, `Rates.table` |
| The corollary of Lemma 13.1; Steps 1 to 5 of Section 13; its Step 6 | `Attacker.close`; `advantage_le`, `test_hybrid_two`; `feasible_checkedTest` |

The names in bold are the statements. The others are steps of the proof, whose constants may differ from the paper's.
[Sanity](EKEM/Sanity) tests the definitions. The problem has instances. A solver that ignores the instance fails, while a table of all instances succeeds, so the assumption holds with exponent 0 and does not hold with a large one. Exhaustive search wins the
game against eKEM itself (`search_wins`). The game also breaks two bad schemes, one of them through a decapsulation query
that is refused for the challenge itself. A solver's results have a probability distribution, and the machine shows
interference. The bits of the random oracle are uniform and independent (`ex_read`). Where a definition asks for "the
solution" of a condition, it is unique (`makeKey_eq_some`, `readMatrix_eq_some`, `decodeKey_eq_some`,
`decodeCiphertext_eq_some`), and the vectors that the encoding of a ciphertext picks exist (`FirstObject.basis_spec`,
`FirstObject.θ_spec`, `SecondObject.basis_spec`). The two codes of an instance are written down by `echelonBasis`, which is a
basis (`span_echelonBasis`, `length_echelonBasis`) in reduced row echelon form as Mathlib defines it (`isReducedRowEchelon`).

Two definitions stop at a limit. `probFrom` follows a program for a given number of instructions, and the probability of a
result is its supremum over all such numbers. Every program in the statements has a bound T on its steps, and no instruction is free (`one_le_steps`), so it halts within T instructions and a larger number makes no difference (`probFrom_eq_probIn`). `expand` reads the fixed number of samples that Section 7.4 prescribes and aborts if too few are accepted (`expand_eq_none`); the probability of an abort is at most 2^-500 (`pr_expand_aborts`). `Correctness` counts an abort as a failure, the game then ends with output 0, and the programs of `Efficiency` report the abort.

## Not formalized

- The attack of Section 2. The paper prints an example and an approximate count, and no theorem. The attack costs of Section 5
  are estimates and are left alone too.
- Proposition 14.1. The theorems are about explicit rejection and true random choices, where the Rust program uses implicit
  rejection and seeds. The definitions cannot be run. Their agreement with Section 7.4 rests on reading and on a
  [copy in Python](../code/checks/definitions.py), made by hand, which reproduces 155 small test vectors of the Rust program.

## Where Lean and the paper differ

Theorem 4.2 has the exponents given in the paper, but a different unit, so neither theorem formally implies the other.

- **The length of a program is its number of lines,** as on a word RAM with addresses of 1024 bits, and no final reset is charged.
  This admits more attackers. It also makes the assumption stronger, and the proof uses that, because its solver is unrolled. If the paper's "length of the description" is in bits, a rough count puts that solver at about 2^363 of the paper's steps, and an arbitrary program of 2^350 steps, with lines that may each name a thousand qubits, at up to 2^369.
- **A query is paid for as a line and each time it is made.** A straight-line attacker therefore pays twice, which by the paper's count is 127 bits rather than 128. A solver pays in the same way, which in this respect makes the assumption weaker. A query line that is never executed is paid for once.
- **The machine.** The paper does not limit the length of an address. A line fixes its qubits and the lengths of its query. A bound
  on steps has to hold for all outcomes of measurements, even those of probability zero. The solver's queries have at most 2^31
  bits each way, and its answer has to leave the fixed coordinates in place.
- **The game.** The limit of 2^27 bytes is for the input and for the output of every query. The index of a key that does not
  exist, or a challenge after the first 2^32, ends the game with output 0.
- **Theorem 11.2** has T₀ = 500 R³, not 250 R³, and 2^-181, not δ₀² ≈ 2^-181.5. Its T counts a query as one step, its query counts include the lines that make the queries, and it requires P ≤ 1000. Proposition 12.1 also has 2^-181 and P ≤ 1000. Lemma 12.2 has (1.002/37)^D instead of 1.1 · 37^-D and needs j ≥ 20, which is enough for the value D = 44 used in the proof.
- **`Efficiency`** is there because the definitions give the results of the algorithms as solutions of equations. Its bound of 2^60
  steps is loose and is not the paper's. It takes the random choices as inputs, valid secret keys, and public keys and
  ciphertexts of the right length.
- **The proof.** The reduction's random choices are fixed as advice, and the attacker gets fresh qubits on each run. The two
  codes are made self-dual once, at the start. The sequential test reads batches of experiments.

To check these proofs, run `python3 check.py ekem-from-code-equivalence` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
