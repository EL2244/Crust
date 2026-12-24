# The Lean proofs

This project proves the main theorem of *EitherKEM: Key Encapsulation from Decoding or LWE*, against classical and quantum attackers, for all three parameter sets and up to 2<sup>20</sup> ciphertexts. The bounds, and the assumed costs of Table 3, are the paper's. In particular, a classical attack on one ciphertext of EitherKEM-1 that beats key search on AES-128, at the cost *T*′ of equation (4.1), gives both a decoder of cost 2<sup>168</sup> and an LWE solver of cost 2<sup>188</sup>. Attackers, reductions and solvers are all programs, and every gate, memory access and query is counted. The quantum theorem covers fewer attackers than the paper's and assumes somewhat more, as the last section explains. The project uses Lean 4.34.1 and Mathlib.

The hash function is a random oracle. The only hypothesis is that one of the two problems is hard. The security and correctness of ShannonKEM are imported from its own project (see [`Companions`](EitherKEM/Companions)), and so are the circuits for its two hashes. The hybrid argument, the sampler and the tail bound behind Lemma 7.3 are imported from `lwe-kem-from-one-instance`.

## What to read

[`Statements.lean`](EitherKEM/Statements.lean) says what is proved. The main theorem depends on five short files: [`Parameters`](EitherKEM/Definitions/Parameters.lean), [`Game`](EitherKEM/Definitions/Game.lean), [`LWEComponent`](EitherKEM/Definitions/LWEComponent.lean), [`Scheme`](EitherKEM/Definitions/Scheme.lean) and [`Assumptions`](EitherKEM/Definitions/Assumptions.lean). These files use the definitions of programs, of ShannonKEM and of decoding from `shannonkem-from-random-codes`, and the definition of LWE from `lwe-kem-from-one-instance`. Altogether this comes to about 1,900 lines. Finite distributions, state vectors, noisy linear equations and binary digits are taken from the shared library, and everything else from Mathlib. The bounds of Theorems 10.4 and 11.5 are in [`Usage`](EitherKEM/Definitions/Usage.lean).

| Paper | Lean | Proof |
|-|-|-|
| Introduction: an attack solves both problems | `AttackSolvesBoth` | `Main/`, `Security` |
| Theorem 4.1 | `ClassicalSecurity`, `QuantumSecurity` | `Security`, `Numbers/` |
| Section 4: the next set makes up for the square root | `OneLevelLower` | `Security` |
| Table 1 | `Sizes` | `Correctness` |
| Lemma 7.3, and failures of the hybrid | `NoKeyIsUnlucky`, `RarelyFails` | `LWE/Failures`, `Correctness` |
| Lemma 10.2, second ciphertexts | `second_ciphertexts` | `Combiner/SecondCiphertexts` |
| Lemma 10.3, the cost of a component | `component_costs` | `Circuits` |
| Theorem 10.4, from the hybrid to one component | `ReducesToShannonKEM`, `ReducesToLWEComponent` | `Combiner` |
| Lemmas 11.2 and 11.3, punctured runs | `one_way_to_hiding`, `IsHidden.rarely_stops` | `Queries/Find`, `Queries/Guess` |
| Lemma 11.4, uniform syndromes | `hybrid_argument` | `Programs/HybridArgument` |
| Theorem 11.5, the LWE component | `LWEComponentIsSecure` | `LWEComponent` |

The theorems hold for any small enough circuits for the key hashes, the digests, `aux` and the message decoder, provided that the decoder returns every decodable message. [`SpecifiedScheme`](EitherKEM/Statements/Specified.lean) says that the [specified](EitherKEM/Definitions/Specified.lean) ones qualify, the decoder with some rule for ties. The specification sets two limits. ShannonKEM tries 100 candidates for a key; if none passes, both games output 0, and `RarelyFails` counts this as a failure. A column of the LWE matrix has a fixed number of spare entries, and `overflow_is_rare` bounds the chance that they run out by 2<sup>−700</sup>.

[`Statements/Sanity.lean`](EitherKEM/Statements/Sanity.lean) tests the definitions. The game is won once both components are exposed. If the ciphertext of ShannonKEM has one more bit that the recipient ignores, one decapsulation query gives an advantage of 0.49 with nothing exposed (Section 6). LWE is hard at cost 1000 and decoding at cost 0, and both classical assumptions fail at some large cost. Quantum hardness of LWE implies classical hardness, and so does the assumption of `lwe-kem-from-one-instance`, at a cost higher by 256 gates for each unknown.

[`Security`](EitherKEM/Security.lean), [`Combiner`](EitherKEM/Combiner.lean) and [`LWEComponent`](EitherKEM/LWEComponent.lean) show why the theorem is true. The folders `Combiner` and `LWE` follow the steps of Sections 10 and 11. `Hashing` and `Queries` say what an attacker cannot find in a random oracle. `Circuits`, `Programs` and `Specified` count the costs.

## Where Lean and the paper differ

Inputs of the random oracle have one length and omit the constant identifiers, and those of ShannonKEM have their own layout. Otherwise the classical theorem is as printed. It even drops the limit on decapsulation queries, and assumes LWE hard only for programs without jumps or a random function. **The quantum theorem is weaker than printed in two ways,** both inherited from the Lean proof for ShannonKEM.

- Quantum programs have no jumps. Classical wires can control gates and exchange qubits, but the sequence of instructions is fixed. Gates, queries and measurements take separate layers. Issuing a gate costs a classical step. An attacker of the paper has to be translated into this form, which is not formalized and is not free. If she addresses many stored qubits by measurement outcomes, the obvious translation raises γ by 13 to 25 bits and a logarithm, as it does for [ShannonKEM](../../000021-shannonkem-from-random-codes/lean/README.md). The solvers in the assumptions are such programs too, so their costs are not exactly the paper's. Any unitary on three qubits is one gate, for which an LWE solver pays 2<sup>12</sup>. An exchange of qubits costs attacker and solver one step, where the paper's programs may need about 2<sup>10</sup>.
- The quantum assumption on decoding has ShannonKEM's instances and the margins of Section 5, but covers more algorithms. One margin serves both instances, where ShannonKEM's paper gives one of them up to 3 bits more. The classical cost may be 2<sup>8</sup> to 2<sup>12</sup> times the printed limit, and the depth has a wider range.

The steps of the proof have their own constants, which the main theorem absorbs.

- Lemma 10.1 is replaced by Lemmas 11.2 and 11.3. For a quantum attacker, this puts a square root on the small terms of Theorems 10.4 and 11.5. Lemma 10.2 is stated as it is used, as a distance between two games, and Lemma 11.1 is part of the proof of 11.2.
- The circuits are plainer and larger. Running ShannonKEM costs 2<sup>48</sup> to 2<sup>50</sup>, up from 2<sup>45</sup>. Running the LWE component costs 2<sup>38.5</sup> to 2<sup>40.3</sup>, up from 2<sup>37</sup>, and the setup 2<sup>56</sup>, up from 2<sup>50</sup>. A test also pays more for each query and gate. In return the attacker's own steps count once, not eight times.
- In Theorem 11.5, Steps 2 and 3 are exchanged, and a table takes the place of the random function *M*.

Two remarks are omitted. The first, at the end of Section 12, is that the theorem survives the consistency tests and the checks for faults. The second, at the end of Section 7.3, is the hybrid's failure bound for every key, which is proved only for each component. The estimates of what attacks cost are not theorems, and the Rust code is not verified.

To check these proofs, run `python3 check.py eitherkem-decoding-or-lwe` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
