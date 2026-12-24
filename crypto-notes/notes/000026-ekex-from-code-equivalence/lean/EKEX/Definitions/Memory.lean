import EKEX.Definitions.Attackers

/-! # A random-access memory -/

noncomputable section
namespace EKEX
open Matrix Shared.Quantum
open scoped Finset
variable {k : ℕ} {W : Type}

abbrev Address (k : ℕ) : Type := Fin k → Bool
abbrev Cell : Type := Fin 64 → Bool

/-- One cell for every address of `k` bits. -/
abbrev Memory (k : ℕ) : Type := Address k → Cell

/-- The wires of an access: the address, one bit that says whether to exchange or to read, and the data register. -/
abbrev Port (k : ℕ) : Type := Fin k ⊕ Unit ⊕ Fin 64

/-- An access exchanges the data register with the addressed cell, or adds the cell to it bit by bit. -/
def Memory.access (memory : Memory k) (port : Port k → Bool) : Cell × Memory k :=
  let address : Address k := fun i => port (.inl i)
  let data : Cell := fun i => port (.inr (.inr i))
  if port (.inr (.inl ())) then (memory address, Function.update memory address data)
  else (fun i => data i ^^ memory address i, memory)

/-- The number of cells that are not zero. -/
def Memory.used (memory : Memory k) : ℕ := #{a | memory a ≠ fun _ => false}

/-! ## Cells that hold qubits -/

/-- Either each address is measured, or addresses may be in superposition. Only the variant eKEX-402 has a theorem for the second. -/
inductive Addressing : Type
  | classical
  | quantum

/-- The outcome of the measurement that comes with an access. For quantum addressing it is constant, so nothing is measured. -/
def Addressing.outcome : Addressing → Address k → Address k
  | .classical, a => a
  | .quantum, _ => fun _ => false

/-- An access through the qubits `w`, as a permutation of the basis states. -/
def accessAt (w : Port k ↪ W) (state : (W → Bool) × Memory k) : (W → Bool) × Memory k :=
  let after := state.2.access (state.1 ∘ w)
  (Function.extend (fun i => w (.inr (.inr i))) after.1 state.1, after.2)

/-- Applies `U` to the wires and leaves the memory alone. -/
def onRegisters [Fintype W] [DecidableEq W] (U : Op (W → Bool)) (ψ : Ket ((W → Bool) × Memory k)) : Ket ((W → Bool) × Memory k) :=
  fun state => (U *ᵥ fun z => ψ (z, state.2)) state.1

end EKEX
