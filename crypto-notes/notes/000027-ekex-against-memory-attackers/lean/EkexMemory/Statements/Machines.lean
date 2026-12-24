import EkexMemory.Statements
import EKEX.Definitions.Machines

/-! # Parts (a) and (b) in the game for circuits

What Lean calls a machine is a circuit that can also access a memory, at addresses that it computes. Unlike a processor it may have keys
revealed, as in part (c), and its steps may all be different and far larger. Like a circuit it always gets Bob's key, which almost never
differs from Alice's, and if it is classical it has its coins wired in. -/

noncomputable section
namespace EkexMemory
open EKEX

/-- What fits into `T` steps. A step has one access and may have 2¹⁰⁰ gates and wires, which is enough to look through all transcripts.
A query to the hash function takes 2¹⁰ steps. Asking for a session takes one, and there are at most 2³² sessions. -/
structure WithinSteps (T accesses queries size sessions : ℕ) : Prop where
  accesses : accesses ≤ T
  queries : 2 ^ 10 * queries ≤ T
  size : size ≤ 2 ^ 100 * T
  sessions : sessions ≤ min T (2 ^ 32)

/-- **132 bits against classical machines.** The cells that are filled at the start count as an access each. -/
def ClassicalMachineSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ T ≥ 1, ∀ n, ∀ M : ClassicalMachine 260 (Fin n → I.Transcript) n,
      WithinSteps T (M.accesses + M.table.used) M.queries M.size n → I.advantage M.strategy ≤ T / 2 ^ 132

/-- **128 bits against quantum machines with classical addresses.** -/
def QuantumMachineSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ T ≥ 1, ∀ n, ∀ M : QuantumMachine G 260 (Fin n → I.Transcript) n,
      WithinSteps T (M.accesses + M.table.used) M.queries M.size n → I.advantage (M.strategy .classical) ≤ T / 2 ^ 128

/-- **128 bits against quantum machines with addresses in superposition** and 2¹³⁶ qubits of memory. -/
def QuantumAddressMachineSecurity : Prop :=
  ∀ G, Assumption G → ∀ I : Implementation eKEX402.protocol, I.Admissible →
    ∀ T ≥ 1, ∀ n, ∀ M : QuantumMachine G 130 (Fin n → I.Transcript) n,
      WithinSteps T M.accesses M.queries M.size n → I.advantage (M.strategy .quantum) ≤ T / 2 ^ 128

end EkexMemory
