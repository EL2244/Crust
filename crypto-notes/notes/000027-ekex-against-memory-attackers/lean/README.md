# eKEX against attackers with memory, in Lean

The paper's theorem is proved for its own protocol and numbers. eKEX-402 is correct, sends 402 GB, and has 128 bits of security against a quantum eavesdropper with random-access memory, in the random-oracle model. The only hypothesis is the paper's assumption, that code equivalence is hard for quantum *circuits* at the 88 listed sizes. As in Assumption 5.1 of the eKEX paper (note 000026), these circuits may query a random oracle, which is independent of the instance and serves to simulate the hash function. Every reduction is a circuit whose gates are counted, and the kernel checks every number.

```lean
def QuantumProcessorSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ E : QuantumProcessor G 260 (I.Transcript × Option Key), ∀ T ≥ 1, ∀ n ≤ 2 ^ 32,
      sessionAdvantage I (E.strategy .classical T n) ≤ (T + E.table.used) / 2 ^ 128
```

## What to read

Like the paper, this project builds on eKEX. It takes the codes, the rounds, the session, the attackers and the form of the assumption from that paper's [EKEX/Definitions](../../000026-ekex-from-code-equivalence/lean/EKEX/Definitions), and imports the proofs about them.

It uses Lean 4.34.1 and Mathlib. To trust the results, read those definitions and then our [Definitions](EkexMemory/Definitions): Dialogue, Strategy (whose tree is listed in StrategyTable), Decoding, Run and Parameters. [Statements](EkexMemory/Statements.lean) is Theorem 5.1. The [further statements](EkexMemory/Statements) are a page or less each, and one of them also uses Values. What the paper calls a machine is a *processor* here. A *machine* is its unrolled form, a circuit with memory accesses.

To see the idea, read [Inverter](EkexMemory/Fingerprint/Inverter.lean), where Eve erases a shuffle and leaves a fingerprint, and then [Collision](EkexMemory/Fingerprint/Collision.lean). Both are about any group that acts freely. [Main](EkexMemory/Main.lean) puts the proof together.

| Paper | Lean | Proved in |
|-|-|-|
| **Theorem 5.1,** correctness | `correctness` | Main |
| (a) | `classicalProcessorSecurity`, `quantumProcessorSecurity` | Main |
| (b) | `quantumAddressSecurity` | Main |
| (c) | `classicalCircuitSecurity`, `quantumCircuitSecurity` | Main |
| **Two parties can run it, in 402 GB** | `programExists` | Program |
| **Memory squares the gates and adds no query** (Section 2; Lemma 17.2 for 2¹³⁶ qubits) | `classicalMemoryIsSquared`, `quantumMemoryIsSquared`, `quantumAddressCost` | Memory |
| The queries set the advantage, up to 2¹³² gates and one session a step (Section 2) | `queriesSetTheAdvantage` | Main |
| **Fingerprints:** from 2³⁴¹ gates to 2⁹²⁰ (Section 3, in round numbers) | `fingerprintsWork` | Fingerprint/Example |
| **73% of the runs are kept** (Section 4) | `keptRunsAgree`, `dialoguesWork` | Run/, Dialogue/ |
| The codes hold the values of the dialogues (Section 8.2) | `commitmentsHoldValues` | Run/Values |
| Lemmas 12.1 and 12.2 | `exchange_eq`, `dialogue_eq_ideal` | Dialogue/ |
| A batch seldom fails (Lemma 12.3, Proposition 12.4) | `eKEX402_failure` | Run/, Decoding/ |
| Section 13 | `Valid.one_run` | Run/ |
| Lemmas 14.4 to 14.6 | `swap_test`, `search`, `HasInverter.fingerprints` | Fingerprint/ |
| Lemmas 14.7 and 14.8 | `HasStateInverter.cosets`, `.prod`, `HasInverter.prod` | Fingerprint/ |
| Lemmas 14.10 and 14.11, Proposition 15.6 | `HasInverter.collision`, `climb` | Fingerprint/ |
| Lemma 15.5 | `Pass.refutes` | Pass/ |
| Theorem 16.1, Table 7 | `Numbers.oneRun` | Numbers/ |
| Proposition 16.2 | `Of402.quantum`, `.hardToGuess`, `.hardToGuess_large` | Levels/ |

Parts (a) and (b) are also proved for machines, which may have keys revealed and use 2¹⁰⁰ gates in a step, and which see at most one session for each step ([Machines](EkexMemory/Statements/Machines.lean)).

The definitions are tested. In `programExists` each party computes each message from its own coins and the bits that have been sent. Sending all messages unencoded is admissible too (`plainEncodingAdmissible`). A processor can be shown a whole session and read from it, and can query and read in superposition (`EKEX/Processor/Examples` and `Interference`). Circuits and processors, classical and quantum, win their games against a protocol that leaks its key (`EKEX/Sanity`, `either_addressing_breaks_leaky`). There are instances of the assumption (`instancesExist`, `echelonIsCanonical`), a solver that ignores its instance fails (`blind_solver_fails`), and a solver with enough gates succeeds (`large_solver_wins`, `exists_inverter`). The parties' uniform choices exist, the codes almost always have the dimensions given in Table 5, and the cutoff in Alice's forcing leaves every message unchanged (Sanity/Draws). What is overheard in the dialogues depends on Alice's bit in the runs that do not end in agreement (`overheard_depends_on_bit`).

## Where Lean and the paper differ

- **The implementation.** The theorem is proved for every admissible implementation. This notion differs from Definition 9.7 of the eKEX paper. The encoding may take 2⁸⁶ gates in place of 2⁶⁰, the samplers may be biased by 2⁻²⁵⁶, and a transcript has a fixed place for each of the eight batches. After a rare exception, the paper's exact session sends a fixed symbol. At that point the Lean protocol goes on, and a program may stop but may not send the symbol. Lean does not model nonces, seeds derived as in Remark 20.2 of that paper, a stop after Bob has sent the hash of his bits (the tag), or his announcement that he aborts. The 402 GB are reached by an implementation of our own, which is admissible in this sense. It is a non-uniform circuit, counted crudely at 2⁹⁷ gates for a message and 2⁸⁷ queries for a party's coins. Added up by hand, the total for eight batches is below 2¹¹¹ gates, not counting the hashing that derives the key. That a computer can run the protocol rests on the measurement of Section 10. That the implementation of Section 12.3 is admissible (Proposition 12.5) is not formalized, and the Rust program is not verified.
- **The processor.** A step is one circuit of up to 2⁴⁰ gates, and in the quantum case one measurement. The paper's step has 2³¹ operations, with measurements and Boolean gates among them. A step that uses only Boolean gates is written with reversible gates on scratch qubits in `Plain.exists_quantum`. Steps that mix them with coins, measurements and quantum gates are left to the reader, and so is the remark that counting instructions costs three bits.
- **The reduction.** The lemmas in the table hold in a different form, with other constants. The parameters differ from the paper's, and only the tolerant pass (Lemma 15.5) is used. One run is hidden with τ = 0.00036 and σ = 0.0008, where Table 7 has 0.000085 and 0.000789. The recursion for a quantum Eve is bounded in closed form. The [scripts](scripts) that chose the parameters are not trusted.

The attacks and their estimates (Section 6) are heuristic, and the session of Section 10 is a measurement. They are not formalized. Nor are the remarks that compare this design with others, such as that both savings would also shrink eKEX.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py ekex-against-memory-attackers` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md). In this folder, `python3 scripts/certificate.py 20 write` regenerates the files in EkexMemory/Numbers/Certificate, and `python3 scripts/ends.py` prints the plans in EkexMemory/Numbers/Ends.lean.
