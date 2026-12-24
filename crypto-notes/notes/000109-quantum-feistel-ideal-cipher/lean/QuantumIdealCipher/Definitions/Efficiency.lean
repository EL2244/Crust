import QuantumIdealCipher.Definitions.Indifferentiability
import Shared.Quantum.Definitions.Efficient
import Shared.Cryptography.Definitions.Levels
import Shared.LinearAlgebra.Definitions.Growth

/-! # Efficient simulators and efficient constructions

These are circuits of NOT, CNOT, Toffoli, Hadamard and T gates and oracle queries, written out as lists by a Turing
machine that runs in polynomial time. Numbers are written in unary. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared Shared.Quantum Complexity Cryptography

/-- How the values of a register are laid out on qubits. -/
class Layout (α : Type) where
  width : ℕ
  bits : α → Fin width → Bool

export Layout (width)

instance : Layout Bool := ⟨1, fun b _ => b⟩
instance {n : ℕ} : Layout (Fin n → Bool) := ⟨n, id⟩
instance {n : ℕ} : Layout (Word n) := ⟨n, fun x i => x i = 1⟩
/-- The number of a round is marked by one bit out of `r`. -/
instance {r : ℕ} : Layout (Fin r) := ⟨r, fun i j => i = j⟩
instance {α β : Type} [Layout α] [Layout β] : Layout (α × β) :=
  ⟨width α + width β, fun p => Fin.append (Layout.bits p.1) (Layout.bits p.2)⟩

/-- A list of gates, each with the numbers of its qubits. The gates 0, 1, 2 and 3 are NOT, CNOT, Toffoli and Hadamard,
the gate `4 + k` is the `k`-th power of T, and the gate `none` is a query. -/
abbrev Code : Type := List (Option (Fin 12) × List ℕ)

def Code.queries (code : Code) : ℕ := code.countP (·.1 = none)

/-- Apart from queries, only the gates with numbers below `k` occur. For `k = 3` the circuit is classical, and for `k = 4`
it may also have Hadamard gates. -/
def Code.Uses (code : Code) (k : ℕ) : Prop := ∀ gate ∈ code, ∀ i, gate.1 = some i → i.val < k

section
variable {Q X Y : Type} [Fintype Q] [DecidableEq Q] [Layout Q] [Layout X] [Layout Y] [AddCommGroup Y]

/-- The gate |x, y⟩ ↦ |x, y + f x⟩. -/
@[reducible] def queryGate (f : X → Y) : QGate :=
  ⟨width (X × Y), basisMap (Function.extend Layout.bits (fun p : X × Y => Layout.bits (p.1, p.2 + f p.1)) id)⟩

/-- The operator that a circuit applies to the register `Q`, if `f` answers its queries. It is unitary unless the
circuit leaves a round number with no mark or several, which the theorems exclude by `IsValid`. In the other layouts
every string is a value. -/
def Code.op (code : Code) (f : X → Y) : Op Q :=
  (codeOp (fun g => g.elim (queryGate f) (numberedGate ·)) (width Q) code).submatrix Layout.bits Layout.bits

/-- A simulator for a known number of queries. Its qubits start in |0⟩, and `prepare` is applied to them once.
In `call`, the qubits of the query and the response are numbered first, and those of the simulator follow. -/
structure CircuitSimulator where
  qubits : ℕ
  prepare : Code
  call : Code

@[reducible] def CircuitSimulator.withOracle (S : CircuitSimulator) (f : X → Y) : StatefulOracle Q :=
  { Memory := Fin S.qubits → Bool, start := S.prepare.op f *ᵥ zeros, call := fun _ => S.call.op f }

/-- One machine writes out the simulator `S a` in time polynomial in `a`. -/
def CircuitSimulator.Generated {α : Type} [Coded α] (S : α → CircuitSimulator) : Prop :=
  PolyTime fun a => ((S a).qubits, (S a).prepare, (S a).call)

/-- **Definition 7.8.** A simulator that is not told the number of queries. The circuit `call j` answers its call number
`j`, and its qubits start in |0⟩. -/
structure UniversalSimulator where
  call : ℕ → Code

/-- The simulator, with enough qubits for all that its first `q` circuits mention. -/
@[reducible] def UniversalSimulator.withOracle (S : UniversalSimulator) (q : ℕ) (f : X → Y) : StatefulOracle Q where
  Memory := Fin (∑ j ∈ Finset.range q, ((S.call j).flatMap (·.2)).sum + 1) → Bool
  start := zeros
  call j := if j < q then (S.call j).op f else 1

/-- One machine writes out circuit number `j` of the simulator `S a` in time polynomial in `a` and `j`. -/
def UniversalSimulator.Generated {α : Type} [Coded α] (S : α → UniversalSimulator) : Prop :=
  PolyTime fun p : α × ℕ => (S p.1).call p.2

/-- The circuit is classical, and with queries to `f` it adds `g x` to `y`, leaving its `m` ancillas clean. -/
def Code.Computes {X' Y' : Type} [DecidableEq X'] [DecidableEq Y'] [Layout X'] [Layout Y'] [Add Y']
    (code : Code) (m : ℕ) (f : X → Y) (g : X' → Y') : Prop :=
  code.Uses 3 ∧
    ∀ x y, (code.op f · ((x, y), fun _ : Fin m => false)) = ket ((x, y + g x), fun _ => false)

end

end QuantumIdealCipher
