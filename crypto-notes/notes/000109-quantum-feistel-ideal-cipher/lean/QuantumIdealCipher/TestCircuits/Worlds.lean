import QuantumIdealCipher.TestCircuits.Operators
import Shared.Quantum.Queries.Basic

/-! # Worlds made of test circuits

A query has control data `Z` and words `P`. For each value of the control data, one test circuit answers it, acting on
these words and on the memory of the world. A query in superposition is answered by the direct sum of these circuits. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {Z P Z' P' C W : Type} [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P]
  [Fintype Z'] [DecidableEq Z'] [Fintype P'] [DecidableEq P']
  [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] {n : ℕ}

/-- The basis states of a control register and some word registers. -/
abbrev Registers (C W : Type) (n : ℕ) : Type := C × (W → Word n)

/-- The operator that answers a query to one interface. -/
def callOp (n : ℕ) (T : Z → TestCircuit C (P ⊕ W)) : Op (Registers Z P n × Registers C W n) :=
  of fun a b =>
    if a.1.1 = b.1.1 then (T a.1.1).op n (a.2.1, Sum.elim a.1.2 a.2.2) (b.2.1, Sum.elim b.1.2 b.2.2) else 0

/-- Sets the control data of the query apart from the registers of its circuit. -/
def callEquiv : Registers Z P n × Registers C W n ≃ Z × Registers C (P ⊕ W) n where
  toFun a := (a.1.1, a.2.1, Sum.elim a.1.2 a.2.2)
  invFun a := ((a.1, a.2.2 ∘ Sum.inl), a.2.1, a.2.2 ∘ Sum.inr)
  left_inv _ := rfl
  right_inv a := by simp

theorem callOp_mulVec (T : Z → TestCircuit C (P ⊕ W)) (ψ : Ket (Registers Z P n × Registers C W n)) :
    callOp n T *ᵥ ψ = (controlled (fun z => (T z).op n) *ᵥ (ψ ∘ callEquiv.symm)) ∘ callEquiv :=
  submatrix_mulVec_equiv (controlled fun z => (T z).op n) ψ callEquiv callEquiv

theorem isUnitary_callOp (T : Z → TestCircuit C (P ⊕ W)) : IsUnitary (callOp n T) :=
  isIsometry_of_normSq fun ψ => by
    rw [callOp_mulVec, normSq_comp_equiv, (isIsometry_controlled fun z => (T z).isUnitary_op).normSq_mulVec,
      normSq_comp_equiv]

/-- Two interfaces to the same memory, with the choice between them in superposition. -/
def eitherCall {Q Q' M : Type} (U : Op (Q × M)) (U' : Op (Q' × M)) : Op ((Q ⊕ Q') × M) :=
  (either U U').submatrix (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)

/-- A world with the memory `C`, `W` and two interfaces, one for round points and one for cipher points. -/
structure World (Z P Z' P' C W : Type) [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    [Fintype W] [DecidableEq W] where
  round : Z → TestCircuit C (P ⊕ W)
  cipher : Z' → TestCircuit C (P' ⊕ W)

/-- The world as the distinguisher meets it. -/
@[reducible] def World.oracle (w : World Z P Z' P' C W) (start : Ket (Registers C W n)) :
    StatefulOracle (Registers Z P n ⊕ Registers Z' P' n) where
  Memory := Registers C W n
  start := start
  call _ := eitherCall (callOp n w.round) (callOp n w.cipher)

end QuantumIdealCipher
