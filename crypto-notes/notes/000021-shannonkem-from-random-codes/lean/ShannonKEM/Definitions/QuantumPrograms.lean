import ShannonKEM.Definitions.Programs
import Shared.Quantum.Definitions.States
/-!
# Programs that control a quantum computer

Between its classical steps, such a program applies layers of gates, hashes in superposition and
measures. It can restart any number of times, keeping its classical state. Its depth is the greatest
number of layers between two restarts. Qubits are free, and so is waiting for classical steps.
Memory is classical: nothing reads it at an address in superposition.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Shared.Quantum

/-- An interface with one kind of query, the hash function, that may be made in superposition. -/
structure QuantumInterface extends Interface where
  hash : Kind
  /-- A query in superposition counts as `cost hash` gates in this many layers. -/
  hashLayers : ℕ

/-! ## Operations on qubits

The qubits are named by a finite type `Q`, so a state gives an amplitude to each string in `Bits Q`. -/

variable {I : QuantumInterface} {W Q ι In Out : Type}

/-- A gate is any unitary on at most three qubits. -/
structure Gate (Q : Type) where
  arity : ℕ
  arity_le : arity ≤ 3
  qubits : Fin arity ↪ Q
  matrix : Op (Bits (Fin arity))
  unitary : IsUnitary matrix

def Gate.apply (g : Gate Q) (ψ : Ket (Bits Q)) : Ket (Bits Q) :=
  fun z => ∑ x, g.matrix (z ∘ g.qubits) x * ψ (Function.extend g.qubits x z)

/-- The query `|x, y⟩ ↦ |x, y + H x⟩`, on each of several registers. -/
def applyQueries (H : Bits In → Bits Out) (registers : ι × (In ⊕ Out) → Q) (ψ : Ket (Bits Q)) :
    Ket (Bits Q) := fun z =>
  ψ (z + Function.extend registers
    (fun (i, p) => ((0 : Bits In) ⧺ H fun a => z (registers (i, inl a))) p) 0)

/-- The part of `ψ` in which the given qubits hold `x`. Its squared length is the probability that
measuring them gives `x`. -/
def collapse (qubits : ι → Q) (x : Bits ι) (ψ : Ket (Bits Q)) : Ket (Bits Q) :=
  fun z => if z ∘ qubits = x then ψ z else 0

/-- All qubits in the state |0⟩. -/
def zeroState : Ket (Bits Q) := fun z => if z = 0 then 1 else 0

/-! ## Programs -/

/-- One instruction of a program with the wires `W` and the qubits `Q`. -/
inductive Instruction (I : QuantumInterface) (W Q : Type)
  /-- A gate, a memory access or a classical query. -/
  | classical (step : Step I.toInterface W)
  /-- A layer of gates on different qubits. Each is applied if all the wires listed with it hold 1. -/
  | gates (layer : List (List W × Gate Q))
    (disjoint : layer.Pairwise fun g g' => ∀ a b, g.2.qubits a ≠ g'.2.qubits b)
  /-- A layer of hash queries in superposition. -/
  | queries (n : ℕ) (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q)
  /-- A layer of measurements. -/
  | measure (n : ℕ) (qubits : Fin n → Q) (outcomes : Fin n → W)
  /-- If the wire holds 1, two qubits exchange their names. This is a classical step, by which the
  program computes on which qubits its later operations act. -/
  | rename (wire : W) (a b : Q)
  /-- Discard all qubits and take new ones. This ends a coherent phase. -/
  | restart

/-- The mean of `f` at the end of the instructions. States are not normalized: the squared length of
`ψ` is the probability of the outcomes so far. -/
def mean [Fintype Q] [DecidableEq Q] (O : I.Oracles) (f : State W → ℝ) :
    List (Instruction I W Q) → State W → Ket (Bits Q) → ℝ
  | [], s, ψ => normSq ψ * f s
  | .classical step :: rest, s, ψ => mean O f rest (step.run O s) ψ
  | .gates layer _ :: rest, s, ψ =>
    mean O f rest s (layer.foldl (fun ψ g => if ∀ w ∈ g.1, s.wires w = 1 then g.2.apply ψ else ψ) ψ)
  | .queries _ registers :: rest, s, ψ => mean O f rest s (applyQueries (O I.hash) registers ψ)
  | .measure _ qubits outcomes :: rest, s, ψ =>
    ∑ x, mean O f rest (s.write outcomes x) (collapse qubits x ψ)
  | .rename w a b :: rest, s, ψ =>
    mean O f rest s (if s.wires w = 1 then fun z => ψ (z ∘ Equiv.swap a b) else ψ)
  | .restart :: rest, s, ψ => normSq ψ * mean O f rest s zeroState

/-- The paper's interleaved program, but without jumps, as in the classical theorems. It has the input
bits `In` and the output bits `Out`. -/
structure QuantumProgram (I : QuantumInterface) (In Out : Type) where
  Wire : Type
  Qubit : Type
  [finite : Fintype Qubit]
  [decidable : DecidableEq Qubit]
  instructions : List (Instruction I (In ⊕ Wire) Qubit)
  output : Out → In ⊕ Wire

attribute [instance] QuantumProgram.finite QuantumProgram.decidable

/-- The probability that the output is `y`. -/
def QuantumProgram.prob (M : QuantumProgram I In Out) (O : I.Oracles) (x : Bits In) (y : Bits Out) :
    ℝ :=
  mean O (fun s => if s.wires ∘ M.output = y then 1 else 0) M.instructions (.start x) zeroState

/-- The probability that the output bit is 1. -/
def QuantumProgram.accepts (E : QuantumProgram I In Unit) (O : I.Oracles) (x : Bits In) : ℝ :=
  E.prob O x fun _ => 1

/-! ## Costs -/

namespace Instruction

/-- Issuing an operation is a classical step too. -/
def classicalCost : Instruction I W Q → ℕ
  | .classical step => step.cost
  | .gates layer _ => (layer.map fun g => g.1.length + 1).sum
  | .queries n _ | .measure n .. => n
  | .rename .. | .restart => 1

/-- A measurement counts as a gate. -/
def gateCount : Instruction I W Q → ℕ
  | .gates layer _ => layer.length
  | .queries n _ => n * I.cost I.hash
  | .measure n .. => n
  | _ => 0

def layers : Instruction I W Q → ℕ
  | .gates .. | .measure .. => 1
  | .queries .. => I.hashLayers
  | _ => 0

/-- The instructions of which a circuit consists. -/
def Reversible : Instruction I W Q → Prop
  | .gates .. | .queries .. | .rename .. => True
  | _ => False

end Instruction

/-- The greatest total weight of a coherent phase, if the current one already has the weight `d`. -/
def longestPhase (weight : Instruction I W Q → ℕ) (d : ℕ) : List (Instruction I W Q) → ℕ
  | [] => d
  | .restart :: rest => max d (longestPhase weight 0 rest)
  | i :: rest => longestPhase weight (d + weight i) rest

namespace QuantumProgram
variable (M : QuantumProgram I In Out)

/-- The paper's T. -/
def classicalCost : ℕ := (M.instructions.map Instruction.classicalCost).sum

/-- The paper's g. -/
def gates : ℕ := (M.instructions.map Instruction.gateCount).sum

/-- The paper's D. -/
def depth : ℕ := longestPhase Instruction.layers 0 M.instructions

/-- A one-circuit program does its classical work and makes all its classical queries first. Then it
runs a single circuit, and measures one qubit as its output. -/
def IsOneCircuit (E : QuantumProgram I In Unit) : Prop :=
  ∃ (steps : List (Step I.toInterface (In ⊕ E.Wire))) (circuit : List _) (answer : E.Qubit),
    (∀ i ∈ circuit, Instruction.Reversible i) ∧
    E.instructions =
      steps.map .classical ++ circuit ++ [.measure 1 (fun _ => answer) fun _ => E.output ()]

end QuantumProgram
end ShannonKEM.KEM
