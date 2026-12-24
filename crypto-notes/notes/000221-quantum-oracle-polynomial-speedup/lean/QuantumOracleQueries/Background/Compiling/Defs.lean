import Shared.Quantum.Circuits.Uniform

/-!
# Operators whose circuits can be written in polynomial time

As in the shared calculus of polynomial time, the parameter `a` ranges over any type, and an algorithm is given its code
`e a`. `PTime e f` says that `f a` is computed from it in polynomial time, and `Listed e ι` that the elements of `ι a` are.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Complexity Shared.Quantum

section
variable {N ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The gate `g` on the qubits `l`. It does nothing unless these are `g.arity` distinct qubits. -/
def gateOn (g : QGate) (l : List ι) : Op (ι → Bool) :=
  if h : ∃ w : Fin g.arity ↪ ι, l = List.ofFn w then onWires h.choose g.matrix else 1

/-- The operator of a circuit that is written as a list of names of gates, each with its qubits. -/
def circuitOp (gate : N → QGate) : List (N × List ι) → Op (ι → Bool)
  | [] => 1
  | c :: code => circuitOp gate code * gateOn (gate c.1) c.2

end

/-- Given `e a`, a classical machine writes in polynomial time a circuit that applies `U a` exactly. The circuit consists of
standard gates and the oracle gates `O`, and its ancillas start and end in `|0⟩`. -/
structure Compiles {α : Type} (e : α → Tree) {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
    (U : ∀ a, Op (ι a → Bool)) {M : Type} [Coded M] (O : M → QGate) : Prop where
  listed : Listed e ι
  circuit : ∃ (k : α → ℕ) (code : ∀ a, List ((ℕ ⊕ M) × List (ι a ⊕ Fin (k a)))), PTime e k ∧ PTime e code ∧
    ∀ a, Implements (circuitOp (Sum.elim numberedGate O) (code a)) (U a)

end QuantumOracleQueries
