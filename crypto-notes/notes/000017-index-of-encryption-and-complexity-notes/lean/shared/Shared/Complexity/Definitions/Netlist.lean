import Shared.Complexity.Definitions.Bits
import Shared.Complexity.Definitions.Encoding

/-!
# Circuits as data

The description of a circuit whose gates have two arguments, for problems and algorithms that take circuits as inputs or
produce them.
-/

noncomputable section

namespace Complexity

/-- Every gate has an operation and two wires (inputs, constants or gates), and every output has a wire. -/
structure Gates (ι κ : Type) (s : ℕ) : Type where
  op : Fin s → F2 → F2 → F2
  (left right : Fin s → ι ⊕ F2 ⊕ Fin s)
  out : κ → ι ⊕ F2 ⊕ Fin s

namespace Gates
variable {ι κ : Type} {s : ℕ} (C : Gates ι κ s) (x : ι → F2)

/-- The value computed by a gate; a wire from a gate that does not precede it counts as zero. -/
def value (g : Fin s) : F2 :=
  let read (v : ι ⊕ F2 ⊕ Fin s) : F2 := v.elim x (Sum.elim id fun g' => if g' < g then value g' else 0)
  C.op g (read (C.left g)) (read (C.right g))
termination_by g

/-- The values at the outputs. -/
def run : κ → F2 := fun k => (C.out k).elim x (Sum.elim id (C.value x))

/-- Gates are numbered in unary, so the code has at least `s ^ 2` bits. -/
instance [Coded ι] [Coded κ] [Finite κ] : Coded (Gates ι κ s) :=
  .comap (fun C : Gates ι κ s => (C.op, C.left, C.right, C.out)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

end Gates

/-- The description of a circuit with inputs `ι` and outputs `κ`: the number of gates, and the gates. -/
abbrev Netlist (ι κ : Type) : Type := Σ s, Gates ι κ s

/-- The map that the circuit computes. -/
def Netlist.run {ι κ : Type} (C : Netlist ι κ) : (ι → F2) → κ → F2 := C.2.run

end Complexity
