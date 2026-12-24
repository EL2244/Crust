import Superlinear.Definitions.Channels

/-! # Quantum circuits with classical and quantum wires

This is the paper's own model, Definition 7.2, as Section 20.1 spells it out. -/

noncomputable section
namespace Superlinear
open Complexity Shared.Quantum

/-- A wire is an input bit, a constant, one of the `a` qubits of the advice, or one of the two outputs of one of the `s`
gates. -/
inductive QWire (In : Type) (a s : ℕ) : Type
  | input (i : In)
  | constant (b : Bool)
  | advice (j : Fin a)
  | gate (g : Fin s) (side : Fin 2)
  deriving DecidableEq, Fintype

/-- Each gate reads two wires and applies a channel to them. A classical wire is measured in the computational basis. It
can then be read any number of times, and each reader gets a new qubit in the basis state that was found. Any other wire
is quantum. It is read at most once, and is discarded if no gate reads it. -/
structure WiredCircuit (In Out : Type) : Type where
  /-- The number of gates. Nothing else is counted. -/
  size : ℕ
  adviceQubits : ℕ
  advice : Op (Fin adviceQubits → Bool)
  /-- The two wires that each gate reads. -/
  reads : Fin size → Fin 2 → QWire In adviceQubits size
  channel : Fin size → Op (Fin 2 → Bool) → Op (Fin 2 → Bool)
  output : Out → QWire In adviceQubits size
  IsClassical : QWire In adviceQubits size → Prop
  isDensity : IsDensity advice
  isChannel : ∀ g, IsChannel (channel g)
  reads_earlier : ∀ g i g' j, reads g i = .gate g' j → g' < g
  /-- No quantum wire is read twice. -/
  reads_once : ∀ g i g' j, reads g i = reads g' j → ¬IsClassical (reads g i) → g = g' ∧ i = j
  input_classical : ∀ i, IsClassical (.input i)
  constant_classical : ∀ b, IsClassical (.constant b)
  output_classical : ∀ o, IsClassical (output o)

open Classical in
/-- The probability that the output on the input `x` lies in `E`.

This is a sum over paths for the density matrix. In each term the wire `w` carries the matrix `|y w⟩⟨z w|`, and the
inputs and constants have their given values. The advice `ρ` contributes its entry `⟨y|ρ|z⟩`, and a gate `Φ` the entry
`⟨y_out| Φ(|y_in⟩⟨z_in|) |z_out⟩`. To measure a wire, or to discard it, is to keep the terms in which its two bits
agree. So all readers of a classical wire get the same `|b⟩⟨b|`. The sum is real, and `re` only changes its type.

For every circuit these numbers form a probability distribution (`WiredCircuit.exists_law`). -/
def WiredCircuit.prob {In Out : Type} [Finite In] (C : WiredCircuit In Out) (x : In → Bool) (E : (Out → Bool) → Prop) :
    ℝ :=
  letI := Fintype.ofFinite In
  Complex.re <| ∑ y : QWire In C.adviceQubits C.size → Bool, ∑ z : QWire In C.adviceQubits C.size → Bool,
    if y ∘ .input = x ∧ y ∘ .constant = id ∧ E (y ∘ C.output) ∧
        ∀ w, C.IsClassical w ∨ (∀ g i, C.reads g i ≠ w) → y w = z w then
      C.advice (y ∘ .advice) (z ∘ .advice) *
        ∏ g, C.channel g (ketbra (ket (y ∘ C.reads g)) (ket (z ∘ C.reads g))) (y ∘ .gate g) (z ∘ .gate g)
    else 0

variable {α β : Type} [Bits α] [Bits β]

/-- The circuit solves the task with bounded error. `task x y` says that `y` is a right answer on the input `x`. -/
def WiredCircuit.Solves (C : WiredCircuit (Idx α) (Idx β)) (task : α → β → Prop) : Prop :=
  ∀ x, 2 / 3 ≤ C.prob (bitsOf x) fun output => ∃ y, task x y ∧ bitsOf y = output

/-- The expected sign of the output, for a circuit with one output bit. -/
def WiredCircuit.bias (C : WiredCircuit (Idx α) Unit) (x : α) : ℝ :=
  C.prob (bitsOf x) (· () = false) - C.prob (bitsOf x) (· () = true)

/-- On every input `x`, one such circuit of at most `s` gates has the output distribution `f x`. -/
def HasWiredCirc (f : α → Law β) (s : ℕ) : Prop :=
  ∃ C : WiredCircuit (Idx α) (Idx β), C.size ≤ s ∧ ∀ x E, (f x).pr (fun y => E (bitsOf y)) = C.prob (bitsOf x) E

end Superlinear
