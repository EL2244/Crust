import Shared.Quantum.Definitions.Adversaries
import Shared.Cryptography.Definitions.Algorithms
import Shared.Complexity.Definitions.Promise

/-! # Quantum attackers, and quantum polynomial time

These are the quantum counterparts of `HasCirc`, `Indist`, `Unpredictable`, `PPT` and `BPP`. As there, a notion of security
is a claim about one size `S` and one advantage `ε`, which a `Level` such as `Polynomially` makes asymptotic. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Cryptography

/-! ## Attackers with advice -/

section Attackers
variable (G : Set QGate) (advice : Advice) {X Y : Type} [Bits X] [Bits Y]

/-- The basis state that holds the bits of `x`. -/
def toBools (x : X) : Idx X → Bool := fun i => decide (bit i x = 1)

/-- One quantum circuit with at most `s` gates and ancillas, given the bits of `x`, outputs the bits of a sample of `f x`.
The law is exact, so the output always spells an element of `Y`. -/
def HasQCirc (f : X → Law Y) (s : ℕ) : Prop :=
  letI := Fintype.ofFinite (Idx X)
  letI := Classical.decEq (Idx X)
  ∃ g, HasQCircuit G advice g s ∧ ∀ x, g (toBools x) = (f x).map toBools

/-- No quantum circuit of size `S` tells `μ` from `ν` with advantage above `ε`. -/
def QIndist (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop := ∀ D : X → Law F2, HasQCirc G advice D S → advantage D μ ν ≤ ε

/-- For `(x, y)` drawn from `μ`, no quantum circuit of size `S` finds the bits of `y` from `x` with probability above `ε`.
There is no such circuit, and the condition is empty, if `y` is longer than `x` by more than `S` bits. -/
def QUnpredictable (μ : Law (X × Y)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : X → Law (Idx Y → F2), HasQCirc G advice A S → (μ.ex fun p => (A p.1).pr fun v => ∀ j, v j = bit j p.2) ≤ ε

end Attackers

/-! ## Circuits as data -/

/-- The standard gates, by number. -/
def numberedGate : ℕ → QGate
  | 0 => .not
  | 1 => .cnot
  | 2 => .toffoli
  | 3 => .hadamard
  | k + 4 => .phase (k * Real.pi / 4)

open Classical in
/-- The gate `g` on the qubits with the numbers `l`. It does nothing unless these are `g.arity` distinct numbers below `n`. -/
def gateAt (n : ℕ) (g : QGate) (l : List ℕ) : Op (Fin n → Bool) :=
  if h : ∃ w : Fin g.arity ↪ Fin n, l = List.ofFn fun i => (w i).val then onWires h.choose g.matrix else 1

/-- The operator of a circuit on `n` qubits that is written as a list of names of gates, each with its qubits. -/
def codeOp {N : Type} (gate : N → QGate) (n : ℕ) : List (N × List ℕ) → Op (Fin n → Bool)
  | [] => 1
  | c :: code => codeOp gate n code * gateAt n (gate c.1) c.2

/-! ## Uniform algorithms -/

/-- On the input `a`, a classical machine writes a circuit, whose gates are standard gates or oracles with names in `M`. The
circuit is run on |0…0⟩, every qubit is measured, and a classical machine computes the output from `a` and the outcome. -/
structure QProgram (M α : Type) (Y : α → Type) : Type where
  qubits : α → ℕ
  code : α → List ((ℕ ⊕ M) × List ℕ)
  output : ∀ a, List Bool → Y a

variable {M α : Type} {X Y : α → Type}

/-- The probability that the output on the input `a` lies in `E`, if the oracle with the name `m` is the gate `O m`. -/
def QProgram.prob (P : QProgram M α Y) (O : M → QGate) (a : α) (E : Y a → Prop) : ℝ :=
  outcomeProb (codeOp (Sum.elim numberedGate O) (P.qubits a) (P.code a) *ᵥ zeros) fun z => E (P.output a (List.ofFn z))

variable [Coded M] [Coded α] [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- Both classical machines run in polynomial time. The number of qubits is written in unary. -/
structure QProgram.IsPolyTime (P : QProgram M α Y) : Prop where
  qubits : PolyTime P.qubits
  code : PolyTime P.code
  output : PolyTime fun p : α × List Bool => P.output p.1 p.2

/-- Given `a`, one quantum algorithm without oracles draws exactly from `μ a` in polynomial time. -/
def QSamplable (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ P : QProgram Empty α Y, P.IsPolyTime ∧ ∀ a E, (μ a).pr E = P.prob Empty.elim a E

/-- Quantum polynomial time: `f a x` is the distribution of the output of one quantum algorithm on the input `a`, `x`. -/
def QPT (f : ∀ a, X a → Law (Y a)) : Prop := QSamplable fun p : Σ a, X a => f p.1 p.2

/-! ## BQP -/

/-- Promise-BQP with the oracles `O`. -/
def InBQPWith (O : M → QGate) (A : PromiseProblem α) : Prop :=
  ∃ P : QProgram M α fun _ => Bool, P.IsPolyTime ∧
    (∀ a ∈ A.yes, 2 / 3 ≤ P.prob O a (· = true)) ∧ ∀ a ∈ A.no, P.prob O a (· = true) ≤ 1 / 3

/-- The languages that a quantum algorithm decides in polynomial time with error at most 1/3. -/
def BQP : Set Lang := {L | InBQPWith Empty.elim (.ofSet L)}

open Classical in
/-- The oracle |x, b⟩ ↦ |x, b ⊕ [x ∈ O]⟩ for the strings `x` of length `k`. -/
@[reducible] def languageGate (O : Lang) (k : ℕ) : QGate :=
  ⟨k + 1, basisMap fun z => Fin.snoc (α := fun _ => Bool) (Fin.init z) (xor (z (Fin.last k)) (decide (List.ofFn (Fin.init z) ∈ O)))⟩

/-- BQP relative to the oracle `O`. -/
def BQPWith (O : Lang) : Set Lang := {L | InBQPWith (languageGate O) (.ofSet L)}

end Shared.Quantum
