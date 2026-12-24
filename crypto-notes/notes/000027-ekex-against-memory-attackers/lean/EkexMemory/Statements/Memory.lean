import EkexMemory.Statements
import EKEX.Definitions.Machines

/-! # What memory squares

A machine is here a circuit that can also access a memory, such as an unrolled processor. Every machine behaves exactly as some plain circuit
does, for every hash function, input and set of keys. The circuit imitates each access by visiting all cells that have been used so far, which
squares the number of gates. But it has not a single query more, and it is the queries that set Eve's advantage.

Each count below also has a term for the machine's own wires and operations, in proportion to its `size`. -/

noncomputable section
namespace EkexMemory
open EKEX
open Complexity (Bits)

/-- The number of queries that a circuit makes. -/
def classicalQueries {In : Type} [Bits In] {n : ℕ} (E : ClassicalEve In n) : ℕ := E.steps.countP fun | .hash .. => true | _ => false

@[inherit_doc classicalQueries]
def quantumQueries {G : GateSet} {In : Type} [Bits In] {n : ℕ} (E : QuantumEve G In n) : ℕ := E.steps.countP fun | .hash _ => true | _ => false

/-- In a classical machine, `T` accesses cost at most `324 T²` gates. A cell that is filled at the start counts as an access. -/
def ClassicalMemoryIsSquared : Prop :=
  ∀ (In : Type) [Bits In] (n T : ℕ) (M : ClassicalMachine 260 In n), M.accesses + M.table.used ≤ T →
    ∃ E : ClassicalEve In n, E.strategy = M.strategy ∧ classicalQueries E = M.queries ∧
      E.gates ≤ 324 * T ^ 2 + 2 ^ 13 * M.size

/-- In a quantum machine with classical addresses, they cost at most about `423 T²` gates. -/
def QuantumMemoryIsSquared : Prop :=
  ∀ (G : GateSet) (In : Type) [Bits In] (n T : ℕ) (M : QuantumMachine G 260 In n), M.accesses + M.table.used ≤ T →
    ∃ E : QuantumEve G In n, E.strategy = M.strategy .classical ∧ quantumQueries E = M.queries ∧
      E.gates ≤ 423 * T ^ 2 + 2 ^ 22 * T + 2 ^ 11 * M.size

/-- An access in superposition visits the whole memory of 2¹³⁶ qubits, with two gates for each qubit. Filling the memory at the start costs
no more than one access. -/
def QuantumAddressCost : Prop :=
  ∀ (G : GateSet) (In : Type) [Bits In] (n : ℕ) (M : QuantumMachine G 130 In n),
    ∃ E : QuantumEve G In n, E.strategy = M.strategy .quantum ∧ quantumQueries E = M.queries ∧
      E.gates ≤ 2 ^ 137 * (M.accesses + 1) + 2 ^ 13 * M.size

/-- **Extra gates do not help.** A quantum circuit with the queries and sessions of `T` steps has advantage at most `T / 2¹²⁸`, even if it has 2¹³² gates
for each step. For example, 2¹⁰⁸ queries and 2²⁵⁰ gates give at most 2⁻¹⁰.

With the simulation above, this makes 125 bits against machines. The main theorem gains the last three because the gates that imitate the
memory are cheaper for the reduction than queries are. -/
def QueriesSetTheAdvantage : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ T ≥ 1, ∀ n ≤ min T (2 ^ 32), ∀ eve : QuantumEve G (Fin n → I.Transcript) n,
      2 ^ 10 * quantumQueries eve ≤ T → eve.gates ≤ 2 ^ 132 * T → I.advantage eve.strategy ≤ T / 2 ^ 128

end EkexMemory
