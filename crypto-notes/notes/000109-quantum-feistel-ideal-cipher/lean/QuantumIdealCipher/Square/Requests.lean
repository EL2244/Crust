import QuantumIdealCipher.Hybrid.Calls
import QuantumIdealCipher.SymbolicExecution.Guards
import QuantumIdealCipher.TestCircuits.Memories

/-! # One request at a time

The control data of a query, such as its round, key and direction, are its *request*. A call is the direct sum of one
test circuit for each request, and an operator on the memory acts on each summand separately. So a call in superposition
can be studied one request at a time. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {Z P C W V : Type} {n : ℕ}

/-- The part of a state in which the query has the request `z`. -/
def atRequest (ψ : Ket (Registers Z P n × Registers C W n)) (z : Z) : Ket (Registers C (P ⊕ W) n) :=
  fun s => ψ (callEquiv.symm (z, s))

theorem atRequest_sub (φ ψ : Ket (Registers Z P n × Registers C W n)) (z : Z) :
    atRequest (φ - ψ) z = atRequest φ z - atRequest ψ z := rfl

variable [Fintype P] [DecidableEq P] [Fintype W] [DecidableEq W]

variable (P) in
/-- A guard on the memory, as a guard on the memory and the words of a query. -/
def Guard.besideQuery (g : Guard C W) : Guard C (P ⊕ W) :=
  ⟨g.circuit.place (QuantumIdealCipher.besideQuery P), g.verdict⟩

/-- For the guard, the words of the query count as known outside. -/
theorem Guard.accepts_besideQuery [AddCommGroup V] [Module F2 V] (g : Guard C W) (K : Submodule F2 V)
    (s : C × (W → V)) (x : P → V) :
    (g.besideQuery P).accepts K (s.1, Sum.elim x s.2) = g.accepts (withWords K x) s := by
  rw [accepts, ← besideQuery_join]
  exact (congrArg (fun t => g.verdict t.1) (g.circuit.run_place (QuantumIdealCipher.besideQuery P) K s ((), x)) :)

variable [Fintype C] (ψ : Ket (Registers Z P n × Registers C W n))

theorem normSq_eq_sum_atRequest [Fintype Z] : normSq ψ = ∑ z, normSq (atRequest ψ z) := by
  rw [← normSq_comp_equiv ψ callEquiv.symm, normSq_eq_sum_fst]
  rfl

variable [DecidableEq C]

theorem atRequest_onMemory (T : TestCircuit C W) (z : Z) :
    atRequest (onMemory (T.op n) ψ) z = (T.place (besideQuery P)).op n *ᵥ atRequest ψ z := by
  funext t
  obtain ⟨⟨s, ⟨⟩, x⟩, rfl⟩ := (besideQuery P).join.surjective t
  rw [TestCircuit.op_place_mulVec]
  rfl

theorem atRequest_guard (g : Guard C W) (z : Z) :
    atRequest (onMemory (g.op n) ψ) z = (g.besideQuery P).op n *ᵥ atRequest ψ z := by
  have verdict (ψ : Ket (Registers Z P n × Registers C W n)) :
      atRequest (onMemory (proj fun m => g.verdict m.1 = true) ψ) z =
        proj (fun s => g.verdict s.1 = true) *ᵥ atRequest ψ z := by
    funext s
    simp only [atRequest, onMemory, proj_mulVec_eq_keep]
    rfl
  have backwards (ψ : Ket (Registers Z P n × Registers C W n)) :
      atRequest (onMemory (g.circuit.op n)ᴴ ψ) z = ((g.circuit.place (besideQuery P)).op n)ᴴ *ᵥ atRequest ψ z := by
    have undone := atRequest_onMemory (onMemory (g.circuit.op n)ᴴ ψ) g.circuit z
    rw [← onMemory_mul, g.circuit.isUnitary_op.mul_conjTranspose, onMemory_one] at undone
    rw [undone, mulVec_mulVec, (TestCircuit.isUnitary_op _).conjTranspose_mul, one_mulVec]
  simp only [Guard.op, onMemory_mul, ← mulVec_mulVec, backwards, verdict, atRequest_onMemory]
  rfl

variable [Fintype Z] [DecidableEq Z] (T : Z → TestCircuit C (P ⊕ W))

theorem callOp_apply (a : Registers Z P n × Registers C W n) :
    (callOp n T *ᵥ ψ) a = ((T a.1.1).op n *ᵥ atRequest ψ a.1.1) (a.2.1, Sum.elim a.1.2 a.2.2) := by
  rw [callOp_mulVec]
  exact controlled_mulVec ..

theorem atRequest_callOp (z : Z) : atRequest (callOp n T *ᵥ ψ) z = (T z).op n *ᵥ atRequest ψ z :=
  funext fun _ => (callOp_apply ψ T _).trans (congrArg _ (Prod.ext rfl (Sum.elim_comp_inl_inr _)))

/-- Placed in a larger memory, the circuits make the same call. -/
theorem extendsCall_attach {R O C' W' : Type} [Fintype R] [Fintype O] [Fintype C'] [DecidableEq C'] [Fintype W']
    [DecidableEq W'] (p : Placement C W R O C' W') (χ : Ket (Registers R O n)) :
    ExtendsCall (p.attach χ) (callOp n T) (callOp n fun z => (T z).place (p.withQuery P)) := by
  classical
  intro ψ
  funext ⟨⟨z, x⟩, m⟩
  obtain ⟨⟨s, r⟩, rfl⟩ := p.join.surjective m
  have slice : (fun t => atRequest (onMemory (p.attach χ) ψ) z ((p.withQuery P).join (t, r))) =
      χ r • atRequest ψ z := by
    funext t
    have joined := p.withQuery_join (t.2 ∘ .inl) (t.1, t.2 ∘ .inr) r
    rw [Sum.elim_comp_inl_inr] at joined
    rw [joined]
    change (p.attach χ *ᵥ fun m => ψ ((z, t.2 ∘ .inl), m)) (p.join ((t.1, t.2 ∘ .inr), r)) = _
    rw [p.attach_mulVec, Function.comp_apply, Equiv.symm_apply_apply]
    exact mul_comm _ _
  rw [callOp_apply, ← p.withQuery_join, TestCircuit.op_place_mulVec, slice, mulVec_smul, onMemory, p.attach_mulVec]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, tensor, callOp_apply]
  exact mul_comm _ _

end QuantumIdealCipher
