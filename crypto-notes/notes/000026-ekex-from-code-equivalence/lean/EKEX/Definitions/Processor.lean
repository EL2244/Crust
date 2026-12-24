import EKEX.Definitions.Memory

/-! # A processor with a memory

This is what the paper calls a machine. (In Lean that word is used for its unrolled form, in Machines.lean.)
It repeats one small circuit on its registers, and the result tells it what to do next: access the memory or
have a new session written into it, and then perhaps query the hash function, and then perhaps stop.

Processor/Examples.lean and Processor/Interference.lean run some small processors. -/

noncomputable section
namespace EKEX
open Complexity Matrix Shared.Quantum
variable {k n L : ℕ} {In : Type} [Bits In]

/-! ## The game -/

/-- The probability that Eve outputs 1. For each session she may name Alice (`true`) or Bob. She is shown the transcript and, unless that party
aborted, its key in the real game and an independent string in the random game. -/
def sessionGame {P : Protocol} (I : Implementation P) (eve : Hash → (Fin n → Bool → I.Transcript × Option Key) → ℝ) (real : Bool) : ℝ :=
  (unif Hash).ex fun H =>
  (unif (Fin n → Seed × Seed)).ex fun seeds =>
  (unif (Fin n → Key)).ex fun random =>
    eve H fun j alice =>
      let R := I.session H (seeds j)
      (R.transcript, (if alice then R.aliceKey else R.bobKey).map fun key => if real then key else random j)

def sessionAdvantage {P : Protocol} (I : Implementation P) (eve : Hash → (Fin n → Bool → I.Transcript × Option Key) → ℝ) : ℝ :=
  |sessionGame I eve true - sessionGame I eve false|

/-! ## Writing a session into the memory -/

/-- Values for `L` consecutive cells. A cell with the value `none` is left alone. -/
abbrev Delivery (L : ℕ) : Type := Fin L → Option Cell

/-- What is written at the address `a`, if the first cell is at `start`. Addresses are binary numbers, and nothing is written beyond the end
of the memory. -/
def Delivery.cell (d : Delivery L) (start a : Address k) : Option Cell :=
  if h : Nat.ofBits start ≤ Nat.ofBits a ∧ Nat.ofBits a - Nat.ofBits start < L then d ⟨_, h.2⟩ else none

def Delivery.write (d : Delivery L) (start : Address k) (memory : Memory k) : Memory k := fun a => (d.cell start a).getD (memory a)

/-! ## What classical and quantum processors have in common -/

/-- A processor with addresses of `k` bits, to which each session shows a value of the type `In`. -/
structure Processor (k : ℕ) (In : Type) [Bits In] : Type where
  /-- The number of bits or qubits in its registers. They start at 0. -/
  wires : ℕ
  few : wires ≤ 2 ^ 40
  /-- What the memory holds at the start. -/
  table : Memory k
  /-- The wires of an access, and the input and output wires of a query. -/
  port : Port k ↪ Fin wires
  hash : Fin 1088 ⊕ Fin 1088 ↪ Fin wires
  /-- The wires that say whether a new session takes the place of the access, whose key is wanted, and where it is to be written. -/
  (session alice : Fin wires) (start : Fin k → Fin wires)
  /-- The wires that say whether a query follows, whether this is the last step, and what the answer is. -/
  (query stop output : Fin wires)
  /-- How a session is laid out in cells. Eve may choose any circuit of 2⁸⁰ gates for this, which is far more than it takes to write the messages
  one after another. The cells have room for a key and eight batches of the longest admissible encoding (`shows_session`). -/
  cells : ℕ
  format : In → Delivery cells
  room : cells ≤ 2 ^ 57 + 2 ^ 10
  efficient : HasCirc format (2 ^ 80)

namespace Processor
variable (E : Processor k In)

abbrev Registers : Type := Fin E.wires → Bool

/-- Whether a step is followed by a query, when `t` steps remain. A query that does not fit is not made, and the processor ends.
A step with a query counts as 2¹⁰ steps, and in the paper as one more. The spare step lets the cell just read decide on the query. -/
def queries (t : ℕ) (z : E.Registers) : Bool := z E.query && decide (2 ^ 10 - 1 ≤ t)

/-- The number of steps that remain after that. -/
def timeLeft (t : ℕ) (z : E.Registers) : ℕ := if z E.stop then 0 else if z E.query then t - (2 ^ 10 - 1) else t

theorem timeLeft_le {E : Processor k In} {t : ℕ} {z : E.Registers} : E.timeLeft t z ≤ t := by unfold timeLeft; split_ifs <;> omega

/-- What request number `j` writes. Requests after the last session write nothing. -/
def deliveries (shown : Fin n → Bool → In) (j : ℕ) (alice : Bool) : Delivery E.cells :=
  if h : j < n then E.format (shown ⟨j, h⟩ alice) else fun _ => none

end Processor

/-! ## Classical processors

The answer to a query overwrites its wires. In a quantum processor it is added to them, as usual. -/

structure ClassicalProcessor (k : ℕ) (In : Type) [Bits In] : Type extends Processor k In where
  /-- The new registers, from the old ones and fresh coins. -/
  step : (Fin wires → Bool) × (Fin wires → Bool) → Fin wires → Bool
  small : HasCirc step (2 ^ 40)

namespace ClassicalProcessor
variable (E : ClassicalProcessor k In)

/-- The probability of the output 1, with `time` steps to go and after `asked` requests for sessions. -/
def run (H : Hash) (deliver : ℕ → Bool → Delivery E.cells) (time asked : ℕ) (state : E.Registers × Memory k) : ℝ :=
  match time with
  | 0 => if state.1 E.output then 1 else 0
  | t + 1 => (unif E.Registers).ex fun coins =>
    let z := E.step (state.1, coins)
    let after := if z E.session then (z, (deliver asked (z E.alice)).write (z ∘ E.start) state.2) else accessAt E.port (z, state.2)
    let answered := Function.extend (E.hash ∘ .inr) (H (after.1 ∘ E.hash ∘ .inl)) after.1
    run H deliver (E.timeLeft t z) (asked + (z E.session).toNat) (if E.queries t z then answered else after.1, after.2)
termination_by time
decreasing_by exact Nat.lt_succ_of_le Processor.timeLeft_le

/-- The processor is cut off after `T` steps, and there are `n` sessions. -/
def strategy (T n : ℕ) (H : Hash) (shown : Fin n → Bool → In) : ℝ := E.run H (E.deliveries shown) T 0 (fun _ => false, E.table)

end ClassicalProcessor

/-! ## Quantum processors

All registers and cells hold qubits. Some *scratch* qubits are measured and reset after each run of the circuit, and the outcome decides what
the step does. They also provide for everything classical: a register is kept classical by copying it into the scratch qubits, a bit is
erased by moving it there, and a coin is a measured Hadamard gate. Written in this usual way, the 2³¹ gates of a step in the paper become fewer
than 2⁴⁰. Lean does that rewriting only for a classical processor without coins (Sanity/ClassicalInside.lean).

The wires `session`, `alice`, `start`, `query` and `stop` are read off the outcome, so they count as 0 unless they are scratch qubits. By the
time of the access, the query and the output, all scratch qubits are 0 again. -/

/-- Measure `outcome`, change the basis states by `f`, and go on with `next`. The vectors are not normalized, so the probabilities add up. -/
def measureThen {S O : Type} [Fintype S] [DecidableEq S] [Fintype O] (outcome : S → O) (f : S → S) (ψ : Ket S) (next : O → Ket S → ℝ) : ℝ :=
  ∑ o, next o (basisMap f *ᵥ proj (outcome · = o) *ᵥ ψ)

/-- Keeps the bits at which `keep` holds, and sets the others to 0. -/
def masked {W : Type} (keep z : W → Bool) : W → Bool := fun w => keep w && z w

structure QuantumProcessor (G : EKEX.GateSet) (k : ℕ) (In : Type) [Bits In] : Type extends Processor k In where
  step : QCircuit G.gates (Fin wires)
  small : step.length ≤ 2 ^ 40
  scratch : Fin wires → Bool

namespace QuantumProcessor
variable {G : EKEX.GateSet} (E : QuantumProcessor G k In) (addressing : Addressing)

abbrev State : Type := Ket (E.Registers × Memory k)

/-- Run the circuit, then measure and reset the scratch qubits. -/
def compute (ψ : E.State) (next : E.Registers → E.State → ℝ) : ℝ :=
  measureThen (masked E.scratch ·.1) (Prod.map (masked (!E.scratch ·)) id) (onRegisters E.step.op ψ) next

/-- Write a session. The old contents of its cells are measured and forgotten. -/
def receive (d : Delivery E.cells) (start : Address k) (ψ : E.State) (next : E.State → ℝ) : ℝ :=
  measureThen (fun state (a : {a // (d.cell start a).isSome}) => state.2 a) (Prod.map id (d.write start)) ψ fun _ => next

/-- Read or exchange a cell. A classical address is measured first. -/
def access (ψ : E.State) (next : E.State → ℝ) : ℝ :=
  measureThen (fun state => addressing.outcome fun i => state.1 (E.port (.inl i))) (accessAt E.port) ψ fun _ => next

/-- The probability of the output 1, with `time` steps to go and after `asked` requests for sessions. -/
def run (H : Hash) (deliver : ℕ → Bool → Delivery E.cells) (time asked : ℕ) (ψ : E.State) : ℝ :=
  match time with
  | 0 => outcomeProb ψ fun state => state.1 E.output
  | t + 1 => E.compute ψ fun z ψ =>
    let finish (asked : ℕ) (ψ : E.State) :=
      run H deliver (E.timeLeft t z) asked (if E.queries t z then onRegisters (onWires E.hash (xorOracle H)) ψ else ψ)
    if z E.session then E.receive (deliver asked (z E.alice)) (z ∘ E.start) ψ (finish (asked + 1)) else E.access addressing ψ (finish asked)
termination_by time
decreasing_by exact Nat.lt_succ_of_le Processor.timeLeft_le

/-- The processor is cut off after `T` steps, and there are `n` sessions. -/
def strategy (T n : ℕ) (H : Hash) (shown : Fin n → Bool → In) : ℝ :=
  E.run addressing H (E.deliveries shown) T 0 (ket (fun _ => false, E.table))

end QuantumProcessor
end EKEX
