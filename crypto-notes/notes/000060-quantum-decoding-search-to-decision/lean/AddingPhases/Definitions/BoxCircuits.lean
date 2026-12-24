import AddingPhases.Definitions.Circuits

/-!
# Circuits that run a black box

To count the runs of a distinguisher, we make it a gate. As in Section 5 it is a function `f : B → F2`, and a run is the unitary
`|x, b⟩ ↦ |x, b + f x⟩`. This is its own inverse, so a run backwards is the same gate. The other gates and their depth are counted
too, since a decoder that may search for the error vector needs no runs at all.
-/

noncomputable section
namespace AddingPhases
open Complexity Shared.Quantum

variable {N ι B X Y : Type} {kind : N → OracleKind} [Bits B] [Bits X] [Bits Y]

/-- A query takes one round, and any other gate none. -/
def Gate.rounds : Gate kind ι → ℕ
  | .gate _ => 0
  | .query _ _ => 1

/-- The queries can be made in `k` rounds of parallel ones. This is `FitsInLayers` when only queries take time. A query that
depends on another, through any chain of gates, comes in a later round. -/
def FitsInRounds (C : List (Gate kind ι)) (k : ℕ) : Prop :=
  ∃ start : Fin C.length → ℕ, (∀ i, start i + (C.get i).rounds ≤ k) ∧
    ∀ i j, i < j → ((C.get i).qubits ∩ (C.get j).qubits).Nonempty → start i + (C.get i).rounds ≤ start j

/-- The box reads the bits of an element of `B` and writes one bit. -/
abbrev boxKind (B : Type) [Bits B] : OracleKind := { inputs := len B, outputs := 1, gates := 1, layers := 1 }

open Classical in
/-- `f` as a function of the bits of its argument, in a fixed order. -/
def boxTable (f : B → F2) : (boxKind B).Table := fun z _ => ∃ x, toQubits x = z ∘ Finite.equivFin (Idx B) ∧ f x = 1

/-- A randomly chosen circuit with an input in `X` and an output in `Y`, whose only oracle is a black box on `B`. -/
structure BoxCircuit (B X Y : Type) [Bits B] [Bits X] [Bits Y] : Type where
  choice : Law (OracleCircuitAlgorithm (gatesOn 3) (fun _ : Unit => (boxKind B).Qubits) (Idx X) (Idx Y))

/-- The probability of the output `y` on the input `x`, when the box is `f`. -/
def BoxCircuit.prob (C : BoxCircuit B X Y) (f : B → F2) (x : X) (y : Y) : ℝ :=
  C.choice.ex fun A => A.prob (fun _ => xorOracle (boxTable f)) (toQubits x) (· = toQubits y)

/-- Every possible choice of the circuit runs the box at most `runs` times, in at most `rounds` rounds. It has at most `size`
gates and ancillas, and at most `depth` layers when a run takes one. -/
def BoxCircuit.Within (C : BoxCircuit B X Y) (runs : ℝ) (rounds : ℕ) (size depth : ℝ) : Prop :=
  ∀ A ∈ C.choice.support,
    A.circuit.queries ≤ runs ∧ FitsInRounds (kind := fun _ => boxKind B) A.circuit rounds ∧ A.size ≤ size ∧
      ∃ d : ℕ, d ≤ depth ∧ FitsInLayers (kind := fun _ => boxKind B) A.circuit d

end AddingPhases
