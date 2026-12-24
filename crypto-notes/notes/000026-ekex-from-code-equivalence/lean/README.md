# eKEX in Lean

The paper's main theorems are proved for its own protocol and numbers. eKEX is correct, two parties can run it in 321 GB, and it has 128 bits of security against quantum circuits and 143 against classical ones, or 62 and 67 against machines with memory. As in the paper, the attacker is passive and the hash function is a random oracle. The only hypothesis is the paper's assumption, that permutation code equivalence is hard at 160 listed sizes for quantum circuits with a random oracle. As in Assumption 5.1, that oracle is independent of the instance and serves to simulate the hash function. Every reduction is a circuit whose gates are counted, and the kernel does all the arithmetic. The project uses Lean 4.34.1 and Mathlib.

```lean
def QuantumSecurity : Prop :=
  ∀ G, Assumption G → ∀ swap (I : Implementation (eKEX.protocol swap)), I.Admissible →
    ∀ n ≤ 2 ^ 32, ∀ eve : QuantumEve G (Fin n → I.Transcript) n, I.advantage eve.strategy ≤ eve.gates / 2 ^ 128

def ProgramExists : Prop :=
  ∀ swap, ∃ I : Implementation (eKEX.protocol swap),
    I.Admissible ∧ I.TwoParty (244 + swap.toNat) (2 ^ 90) ∧ I.FewQueries (2 ^ 80) ∧ I.Decodable (2 ^ 86) ∧ I.meanBytes ≤ 321 * 10 ^ 9
```

## What to read

To trust the results, read [Definitions](EKEX/Definitions) in the order Codes, Commitments, Rounds, HalfBatch, Session, Run, Program, Attackers, Parameters, and then the four [statements](EKEX/Statements.lean), about 1,100 lines in all. They rest on Mathlib, and on the shared library's finite distributions, linear codes, and Boolean and quantum circuits, about 900 lines more. The statements about [memory](EKEX/Statements/Processors.lean) also use Memory and Processor; Machines is only a step in their proof. The [sanity statements](EKEX/Statements/Sanity.lean) and the folder [Sanity](EKEX/Sanity) check the definitions. The games can be won against a leaky protocol, by circuits and by processors, and a circuit may be given every bit of the unencoded messages. In every program that two parties can run, the bits that are sent almost always determine Bob's string up to four places (`messages_determine_bits`). The string is therefore hidden only from an Eve whose gates are counted. A solver that does not look at the instance fails, while one that has a table of all instances solves short codes.

To see the idea, read [Stories](EKEX/Statements/Stories.lean), then [Hiding](EKEX/Hiding.lean), which has the four facts through which the assumption enters, and then [Main](EKEX/Main.lean). The files in the last column open with an overview.

| Paper | Lean | Start at |
|-|-|-|
| **Theorem 5.2** | `correctness`, `quantumSecurity`, `classicalSecurity` | `Main`, `Sessions` |
| **321 GB in 245 messages**; Section 14.6 | `programExists` | `Program`, `Size/Encoding` |
| **Theorem 22.3** | `quantumProcessorSecurity`, `classicalProcessorSecurity` | `Processor/Security`, `Memory/Levels` |
| **The two stories**; parts of Lemmas 14.2, 14.3 and 14.5(a) | `boxesHoldNumbers`, `storiesAgree`, `keptRunsAgree` | `Stories` |
| Sections 13.1 to 13.4, Lemmas 16.8 and 16.13 | `Forgets.variance_le`, `variance_resample_le`, `Decays.variance_le` | `Geometry` |
| Lemmas 9.5 and 14.5(b), Section 15 | `Sized.close_decode`, `assemble_isolate`, `Valid.one_run` | `Run` |
| Lemmas 16.3, 16.4 and 16.14 | `Quantum.filter`, `.search`, `.seek` | `Quantum/Rules` |
| Lemmas 16.16 and 16.18 | `exists_pass`, `Inverter.refutes` | `Inverter` |
| Sections 13.5 and 13.6, Lemma 16.12, Propositions 16.22 and 16.23, Section 18 | `unmatchable_of_layers`, `weak_of_refutes`, `hidesOrigin`, `smallIfMixed`, `hidesNegation` | `Masks` |
| Proposition 17.2 | `hidesBlank`, `hidesNoise` | `Ends` |
| Theorem 19.3, Section 21 | `Numbers.one_run` | `Numbers/OneRun` |
| Section 20 | `sound_batch` | `DirectProduct`, `Sessions` |

## Where Lean and the paper differ

In the statements:

- Rounds are numbered upwards, and every move is defined on all inputs. Where the paper sends a fixed symbol after a rare exception, the Lean protocol goes on. A program may stop there, as the paper's does, but may not go on with the symbol. Stops are counted in all eight batches, reached or not.
- A code of length N is written as an N × N matrix: its echelon basis with zero rows inserted. The code appears in this form in the solver's input as well. Before they are encoded, messages refer to this basis, while the paper's packed messages use the systematic one.
- An admissible program may also be biased by 2⁻²⁵⁶, and its encoding may take 2⁸⁶ gates. All batches are encoded at one length, and a transcript has a fixed place for each of the eight, where the paper writes them one after the other. The model does not include nonces, derived seeds, a stop after the tag or an announcement that Bob aborts.
- The program that is shown to exist has samplers and an encoding of its own, and it is a non-uniform circuit. Its 2⁹⁰ gates for a message and 2⁸⁰ queries for a party's coins are a crude count, which comes to 2¹⁰² for a session. That lies below the 2¹²⁸ gates of an Eve who is a circuit, but above the 2⁶² and 2⁶⁷ steps of a processor. The count leaves out the hashing for tag, confirmation and key, and Alice's search for Bob's string. That a computer can handle eKEX rests on the paper's measurement. The samplers of Section 14.6 and the Rust program are not verified.
- The machines of the paper are called processors. Their theorem is stated for every admissible implementation of at most 321 GB, and they see every bit of it (`compactShowsAll`); it is not stated by name for the implementation of Section 14.6. A step may have 2⁴⁰ gates. A quantum processor has only qubits. It can run a classical processor without coins (`Plain.exists_quantum`); a comment argues that its qubits can also be used for coins, and for classical registers alongside quantum ones. Remark 22.6, on programs, is left out.

In the proof, the lemmas in the table hold in a different form, with other constants, and the numbers for the 241 masks were searched for afresh (scripts/certificate.py, which is not trusted). One run is hidden with τ = 0.00101 and σ = 0.00059 from 2¹³⁵ gates on, where Table 7 has 0.001634 and 0.000572. One lemma on forgetting isotropic dimensions replaces Lemmas 13.7, 17.5 and 18.1, and a few uses of it replace Lemma 18.2. The solver for the two ends matches only some twenty parity checks, the walk mixes by a renewal argument, and eight squared sines replace the Fourier series of Lemma 15.15.

The attacks and their estimates (Section 6 and Appendix A) are heuristic and are not formalized, nor are the measurements of Section 10.

To check these proofs, run `python3 check.py ekex-from-code-equivalence` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md). In this folder, `python3 scripts/certificate.py 0.3 write` writes the files in EKEX/Numbers/Certificate again.
