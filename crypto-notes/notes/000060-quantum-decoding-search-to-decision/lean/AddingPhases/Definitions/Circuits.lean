import Shared.Complexity.Definitions.Bits
import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Circuits

/-!
# Quantum circuits with coins, their size and their depth

This is the model of Section 3. The library's `OracleCircuitAlgorithm` is a list of gates and queries that acts on the input
and on ancillas in the state 0, after which some qubits are measured, and `gatesOn 3` is the set of all unitaries on at most
three qubits. We add the coins, which are a random choice of the circuit and random oracles, and say how size and depth are
counted.
-/

noncomputable section
namespace AddingPhases
open Complexity Shared.Quantum

/-- A kind of random oracle: the lengths of its input and output, and the numbers of gates and layers that a query counts as. The
theorems hold for every set of kinds. They are of interest when a query has a positive price, since free queries can stand in for
gates. -/
structure OracleKind : Type where
  inputs : ℕ
  outputs : ℕ
  gates : ℕ
  layers : ℕ

/-- The qubits on which a query acts. -/
abbrev OracleKind.Qubits (k : OracleKind) : Type := Fin k.inputs ⊕ Fin k.outputs

/-- The functions from which the oracle is drawn. -/
abbrev OracleKind.Table (k : OracleKind) : Type := (Fin k.inputs → Bool) → Fin k.outputs → Bool

variable {N ι : Type} {kind : N → OracleKind}

/-- A unitary on at most three of the qubits `ι`, or a query to one of the oracles `a : N`. -/
abbrev Gate (kind : N → OracleKind) (ι : Type) : Type := QOracleGate (gatesOn 3) (fun a => (kind a).Qubits) ι

def Gate.size : Gate kind ι → ℕ
  | .gate _ => 1
  | .query a _ => (kind a).gates

def Gate.layers : Gate kind ι → ℕ
  | .gate _ => 1
  | .query a _ => (kind a).layers

def Gate.qubits : Gate kind ι → Set ι
  | .gate g => Set.range g.wires
  | .query _ wires => Set.range wires

/-- The gates can be scheduled in `d` layers so that, of two gates that share a qubit, the earlier one ends before the later
one starts. In particular there is no free fan-out. -/
def FitsInLayers (C : List (Gate kind ι)) (d : ℕ) : Prop :=
  ∃ start : Fin C.length → ℕ, (∀ i, start i + (C.get i).layers ≤ d) ∧
    ∀ i j, i < j → ((C.get i).qubits ∩ (C.get j).qubits).Nonempty → start i + (C.get i).layers ≤ start j

/-- A circuit with an input in `X` and an output in `Y`, which has one qubit for each bit of these. It is chosen at random,
and may query any number of independent random oracles whose kinds are in `K`. For `K = ∅` there are no oracles. -/
structure Circuit (K : Set OracleKind) (X Y : Type) [Bits X] [Bits Y] : Type 1 where
  Oracle : Type
  [finite : Finite Oracle]
  kind : Oracle → OracleKind
  kind_mem : ∀ a, kind a ∈ K
  choice : Law (OracleCircuitAlgorithm (gatesOn 3) (fun a => (kind a).Qubits) (Idx X) (Idx Y))

attribute [instance] Circuit.finite

variable {K : Set OracleKind} {X Y : Type} [Bits X] [Bits Y]

scoped instance : Fintype (Idx X) := Fintype.ofFinite _
scoped instance : DecidableEq (Idx X) := Classical.decEq _

/-- The basis state that holds `x`. -/
def toQubits (x : X) : Idx X → Bool := fun i => bit i x = 1

/-- The probability of the output `y` on the input `x`. The circuit and its oracles are independent of each other and of `x`. -/
def Circuit.prob (C : Circuit K X Y) (x : X) (y : Y) : ℝ :=
  C.choice.ex fun A => (unif (∀ a, (C.kind a).Table)).ex fun table =>
    A.prob (fun a => xorOracle (table a)) (toQubits x) (· = toQubits y)

/-- Every possible choice of the circuit has at most this size and depth. The size counts the gates, the qubits including the
input, and the measurements. The measurements take the last layer. -/
def Circuit.Within (C : Circuit K X Y) (size depth : ℕ) : Prop :=
  ∀ A ∈ C.choice.support,
    (A.circuit.map Gate.size).sum + (len X + A.ancillas) + len Y ≤ size ∧ ∃ d < depth, FitsInLayers A.circuit d

end AddingPhases
