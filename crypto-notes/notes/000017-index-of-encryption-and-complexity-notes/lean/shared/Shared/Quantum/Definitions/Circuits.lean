import Shared.Quantum.Definitions.States

/-! # Quantum circuits

The qubits of a circuit are named by a finite type `ι`, so its basis states are the strings `ι → Bool`. A circuit is a list
of gates from a set `G`, which a statement asks to be unitary. Measurements are deferred to the end. -/

noncomputable section
namespace Shared.Quantum
open Matrix
variable {ι κ : Type}

/-! ## Gates -/

/-- A gate is a matrix on some number of qubits. Unitarity is asked of a set of gates, as in `gatesOn` and `IsGateSet`. -/
structure QGate : Type where
  arity : ℕ
  matrix : Op (Fin arity → Bool)

/-- The matrix of a gate on one qubit, from its entries `a b / c d`. -/
def oneQubit (a b c d : ℂ) : Op (Fin 1 → Bool) :=
  of fun y x => if y 0 then (if x 0 then d else c) else (if x 0 then b else a)

namespace QGate
@[reducible] def not : QGate := ⟨1, basisMap fun x => ![!x 0]⟩
@[reducible] def cnot : QGate := ⟨2, basisMap fun x => ![x 0, xor (x 1) (x 0)]⟩
@[reducible] def toffoli : QGate := ⟨3, basisMap fun x => ![x 0, x 1, xor (x 2) (x 0 && x 1)]⟩
@[reducible] def hadamard : QGate := ⟨1, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • oneQubit 1 1 1 (-1)⟩
/-- Multiplies |1⟩ by e^(iθ). The gates Z, S and T have θ = π, π/2 and π/4. -/
@[reducible] def phase (θ : ℝ) : QGate := ⟨1, oneQubit 1 0 0 (Complex.exp (θ * Complex.I))⟩
end QGate

/-- NOT, CNOT, Toffoli and Hadamard. These suffice, up to a small error, for computations with a classical input and output
(Shi; Aharonov). Their entries are real, so they do not perform every operation on a given state. -/
def toffoliHadamard : Set QGate := {.not, .cnot, .toffoli, .hadamard}

/-- The usual finite universal set: NOT, CNOT, Toffoli, Hadamard and the eight powers of T. -/
def standardGates : Set QGate := toffoliHadamard ∪ Set.range fun k : Fin 8 => .phase ((k : ℕ) * Real.pi / 4)

/-- All unitaries on at most `k` qubits, with exact complex entries. -/
def gatesOn (k : ℕ) : Set QGate := {g | g.arity ≤ k ∧ IsUnitary g.matrix}

/-- "A fixed finite set of gates that contains NOT, CNOT, Toffoli and Hadamard". Its gates can be arbitrarily large, so it must
be fixed before the size of the problem. -/
structure IsGateSet (G : Set QGate) : Prop where
  finite : G.Finite
  isUnitary : ∀ g ∈ G, IsUnitary g.matrix
  contains : toffoliHadamard ⊆ G

/-! ## Circuits -/

open Classical in
/-- `U` on the distinct qubits `w`, and the identity on the others. -/
def onWires (w : κ ↪ ι) (U : Op (κ → Bool)) : Op (ι → Bool) :=
  of fun y x => if ∀ i, i ∉ Set.range w → y i = x i then U (y ∘ w) (x ∘ w) else 0

/-- A gate of the set `G`, with the distinct qubits on which it acts. -/
structure PlacedGate (G : Set QGate) (ι : Type) : Type where
  gate : QGate
  mem : gate ∈ G
  wires : Fin gate.arity ↪ ι

/-- A circuit over the gate set `G`. Its first gate acts first, and its number of gates is its `length`. -/
abbrev QCircuit (G : Set QGate) (ι : Type) : Type := List (PlacedGate G ι)

variable {G : Set QGate}

def PlacedGate.op (g : PlacedGate G ι) : Op (ι → Bool) := onWires g.wires g.gate.matrix

/-- The operator that a circuit applies. -/
def QCircuit.op [Fintype ι] [DecidableEq ι] : QCircuit G ι → Op (ι → Bool)
  | [] => 1
  | g :: C => QCircuit.op C * g.op

/-- The gates can be put in `d` layers so that, of two gates that share a qubit, the earlier is in an earlier layer. -/
def QCircuit.DepthAtMost (C : QCircuit G ι) (d : ℕ) : Prop :=
  ∃ layer : Fin C.length → Fin d, ∀ i j, i < j → (∃ a b, (C.get i).wires a = (C.get j).wires b) → layer i < layer j

/-! ## Circuits with a classical input and output -/

/-- A circuit that acts on the input bits `In` and some ancillas, after which the qubits `output` are measured. -/
structure CircuitAlgorithm (G : Set QGate) (In Out : Type) : Type where
  ancillas : ℕ
  circuit : QCircuit G (In ⊕ Fin ancillas)
  output : Out ↪ In ⊕ Fin ancillas

/-- The basis state `x` beside the state `σ` of the ancillas. -/
def inputState [Fintype ι] (x : ι → Bool) (σ : Ket (κ → Bool)) : Ket (ι ⊕ κ → Bool) :=
  fun z => ket x (z ∘ Sum.inl) * σ (z ∘ Sum.inr)

/-- All qubits in the state |0⟩. -/
def zeros [Fintype ι] : Ket (ι → Bool) := ket fun _ => false

/-- `V` applies `U` to the qubits `ι`, with the help of ancillas `κ` that start and end in |0⟩. -/
def Implements [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (V : Op (ι ⊕ κ → Bool)) (U : Op (ι → Bool)) : Prop :=
  ∀ x, V *ᵥ inputState x zeros = fun z => U (z ∘ Sum.inl) x * zeros (z ∘ Sum.inr)

namespace CircuitAlgorithm
variable {In Out : Type} [Fintype In] [DecidableEq In]

/-- The number of gates and ancillas. The input qubits are not counted. -/
def size (A : CircuitAlgorithm G In Out) : ℕ := A.circuit.length + A.ancillas

/-- The probability that the output on input `x` lies in `E`, if the ancillas start in the advice state `σ`. -/
def probWithAdvice (A : CircuitAlgorithm G In Out) (σ : Ket (Fin A.ancillas → Bool)) (x : In → Bool)
    (E : (Out → Bool) → Prop) : ℝ :=
  outcomeProb (A.circuit.op *ᵥ inputState x σ) fun z => E (z ∘ A.output)

/-- The probability that the output on input `x` lies in `E`. The ancillas start in |0⟩. -/
def prob (A : CircuitAlgorithm G In Out) (x : In → Bool) (E : (Out → Bool) → Prop) : ℝ := A.probWithAdvice zeros x E

end CircuitAlgorithm

/-! ## Circuits with oracle gates -/

/-- A gate of `G`, or a call to one of the oracles `a : N`. The qubits of oracle `a` are named by `Q a`. A call is neither
controlled nor inverted, unless such an oracle is among those supplied. -/
inductive QOracleGate (G : Set QGate) {N : Type} (Q : N → Type) (ι : Type) : Type
  | gate (g : PlacedGate G ι)
  | query (a : N) (wires : Q a ↪ ι)

abbrev QOracleCircuit (G : Set QGate) {N : Type} (Q : N → Type) (ι : Type) : Type := List (QOracleGate G Q ι)

variable {N : Type} {Q : N → Type}

/-- The operator that the circuit applies, if oracle `a` is the unitary `O a`. -/
def QOracleCircuit.op [Fintype ι] [DecidableEq ι] : QOracleCircuit G Q ι → (O : ∀ a, Op (Q a → Bool)) → Op (ι → Bool)
  | [], _ => 1
  | .gate g :: C, O => QOracleCircuit.op C O * g.op
  | .query a w :: C, O => QOracleCircuit.op C O * onWires w (O a)

/-- The number of oracle gates. -/
def QOracleCircuit.queries (C : QOracleCircuit G Q ι) : ℕ := C.countP fun | .gate _ => false | .query _ _ => true

/-- The oracle |x, y⟩ ↦ |x, y ⊕ f x⟩ on qubits. -/
def xorOracle [Fintype ι] [Fintype κ] (f : (ι → Bool) → κ → Bool) : Op (ι ⊕ κ → Bool) :=
  basisMap fun z => Sum.elim (z ∘ Sum.inl) fun k => xor (z (.inr k)) (f (z ∘ Sum.inl) k)

/-- A circuit with oracle gates, a classical input and a classical output. -/
structure OracleCircuitAlgorithm (G : Set QGate) (Q : N → Type) (In Out : Type) : Type where
  ancillas : ℕ
  circuit : QOracleCircuit G Q (In ⊕ Fin ancillas)
  output : Out ↪ In ⊕ Fin ancillas

namespace OracleCircuitAlgorithm
variable {In Out : Type} [Fintype In] [DecidableEq In]

/-- The number of gates and ancillas. An oracle gate counts as one gate. -/
def size (A : OracleCircuitAlgorithm G Q In Out) : ℕ := A.circuit.length + A.ancillas

/-- The probability that the output on input `x` lies in `E`, if the ancillas start in the advice state `σ`. -/
def probWithAdvice (A : OracleCircuitAlgorithm G Q In Out) (σ : Ket (Fin A.ancillas → Bool)) (O : ∀ a, Op (Q a → Bool))
    (x : In → Bool) (E : (Out → Bool) → Prop) : ℝ :=
  outcomeProb (A.circuit.op O *ᵥ inputState x σ) fun z => E (z ∘ A.output)

/-- The probability that the output on input `x` lies in `E`. The ancillas start in |0⟩. -/
def prob (A : OracleCircuitAlgorithm G Q In Out) (O : ∀ a, Op (Q a → Bool)) (x : In → Bool) (E : (Out → Bool) → Prop) : ℝ :=
  A.probWithAdvice zeros O x E

end OracleCircuitAlgorithm

end Shared.Quantum
