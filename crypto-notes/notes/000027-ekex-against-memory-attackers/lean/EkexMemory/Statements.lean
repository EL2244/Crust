import EkexMemory.Definitions.Parameters
import EKEX.Definitions.Processor

/-! # The security of eKEX-402 (Theorem 5.1)

Eve is passive, and the hash function is a random oracle. She sees up to 2³² sessions, and has to tell their keys from random strings.
Each statement is about every admissible implementation of the protocol. Statements/Program.lean says that two parties can run one. -/

noncomputable section
namespace EkexMemory
open EKEX

/-- The one assumption: over the field with 53 elements, plain code equivalence is hard at the 88 listed sizes for quantum circuits
with a random oracle. -/
def Assumption (G : GateSet) : Prop := ∀ N k P, (N, k, P) ∈ triples → PCE G 53 N k P

/-- **Correctness.** Both parties abort with probability below 2⁻⁶⁴. The probability that exactly one aborts, or that their keys
differ, is below 2⁻²¹⁹. -/
def Correctness : Prop :=
  ∀ I : Implementation eKEX402.protocol, I.Admissible →
    (I.randomSession.pr fun R => R.aliceKey = none ∧ R.bobKey = none) < 1 / 2 ^ 64 ∧
    (I.randomSession.pr fun R => R.aliceKey ≠ R.bobKey) < 1 / 2 ^ 219

/-! ## (a) A memory with classical addresses

Eve is a processor with 2²⁶⁰ cells of memory, and runs for `T` steps. Each cell that is filled at the start counts as one more step. -/

/-- **132 bits against a classical processor.** The assumption is still the quantum one. -/
def ClassicalProcessorSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ E : ClassicalProcessor 260 (I.Transcript × Option Key), ∀ T ≥ 1, ∀ n ≤ 2 ^ 32,
      sessionAdvantage I (E.strategy T n) ≤ (T + E.table.used) / 2 ^ 132

/-- **128 bits against a quantum processor.** -/
def QuantumProcessorSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ E : QuantumProcessor G 260 (I.Transcript × Option Key), ∀ T ≥ 1, ∀ n ≤ 2 ^ 32,
      sessionAdvantage I (E.strategy .classical T n) ≤ (T + E.table.used) / 2 ^ 128

/-! ## (b) A quantum random-access memory -/

/-- **128 bits against a quantum processor with addresses in superposition** and 2¹³⁰ cells, which is 2¹³⁶ qubits. All of them may be
filled at the start, at no charge. -/
def QuantumAddressSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ E : QuantumProcessor G 130 (I.Transcript × Option Key), ∀ T ≥ 1, ∀ n ≤ 2 ^ 32,
      sessionAdvantage I (E.strategy .quantum T n) ≤ T / 2 ^ 128

/-! ## (c) Circuits

Here Eve may also have any of the real keys revealed. -/

/-- **143 bits against classical circuits.** -/
def ClassicalCircuitSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ n ≤ 2 ^ 32, ∀ eve : ClassicalEve (Fin n → I.Transcript) n, I.advantage eve.strategy ≤ eve.gates / 2 ^ 143

/-- **128 bits against quantum circuits.** -/
def QuantumCircuitSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ n ≤ 2 ^ 32, ∀ eve : QuantumEve G (Fin n → I.Transcript) n, I.advantage eve.strategy ≤ eve.gates / 2 ^ 128

end EkexMemory
