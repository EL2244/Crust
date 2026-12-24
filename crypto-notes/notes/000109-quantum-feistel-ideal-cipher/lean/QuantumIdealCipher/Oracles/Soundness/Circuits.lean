import QuantumIdealCipher.Oracles.Soundness.Computations
import QuantumIdealCipher.Oracles.Compress
import QuantumIdealCipher.TestCircuits.PlacedOperators
import QuantumIdealCipher.Background.Renaming
import Shared.Quantum.Circuits.Gates

/-! # Circuits whose queries the compressed oracle answers

The test circuit `T.compress s` stands in the relation `Compresses` to the circuit with queries `T`. For one query this
is the direct sum, over the query points, of what `Query.circuit_closed` and `Follows.respond` say. -/

noncomputable section
namespace QuantumIdealCipher
open Finset Matrix Shared.Quantum
open scoped Kronecker
set_option synthInstance.maxSize 2048
variable {σ : Shape} {s n : ℕ} {C W : Type}

theorem Oracle.ask_involutive {V : Type} [AddCommGroup V] [Module F2 V] (O : Oracle σ V) :
    (O.ask (C := C) (W := W)).Involutive := by
  refine fun u => Prod.ext rfl ?_
  ext ((_ | _) | _) <;> simp [Oracle.ask, add_add_cancel_right]

namespace Compressed

/-! ## One query -/

/-- The registers of a query. -/
abbrev Question (σ : Shape) (n : ℕ) : Type := σ.Request × (σ.Port → Word n)

/-- A query is a point and a response. -/
def question : (Σ _ : Point σ (Word n), σ.Block (Word n)) ≃ Question σ n where
  toFun p := ((p.1.back, p.1.tag), Sum.elim p.1.word p.2)
  invFun u := ⟨⟨u.1.1, u.1.2, fun a => u.2 (.inl a)⟩, fun l => u.2 (.inr l)⟩
  left_inv _ := rfl
  right_inv u := Prod.ext rfl (Sum.elim_comp_inl_inr u.2)

/-- A query and the memory of the oracle make up the registers of `Query.circuit`. -/
def withMemory : Question σ n × Memory σ s n ≃ (σ.Request × Hidden σ s) × (σ.Port ⊕ Cells σ s → Word n) :=
  (Placement.mk (.refl _) (.refl _)).join

/-- One query to the oracle `O`. -/
def trueQuery (O : Oracle σ (Word n)) (u : Question σ n) : Question σ n :=
  question ⟨(question.symm u).1, (question.symm u).2 + O.answer (question.symm u).1⟩

theorem trueQuery_involutive (O : Oracle σ (Word n)) : (trueQuery O).Involutive := by
  intro u
  obtain ⟨⟨z, y⟩, rfl⟩ := question.surjective u
  exact congrArg (fun y => question ⟨z, y⟩) (add_add_cancel_right y (O.answer z))

/-- One query to the compressed oracle. -/
def queryOp (σ : Shape) (s n : ℕ) : Op (Question σ n × Memory σ s n) :=
  ((Query.circuit σ s).op n).submatrix withMemory withMemory

theorem queryOp_repAll (φ : Question σ n → SetState σ n) :
    queryOp σ s n *ᵥ repAll φ = repAll fun u =>
      respond s (question.symm u).1 (fun y => φ (question ⟨(question.symm u).1, y⟩)) (question.symm u).2 := by
  have closed : repAll (s := s) φ ∘ withMemory.symm = Query.closed (fun z y => φ (question ⟨z, y⟩)) s := by
    funext u
    obtain ⟨z, y, T, cursor, rfl⟩ := Query.state_surjective u
    rfl
  rw [queryOp, submatrix_mulVec_equiv, closed, Query.circuit_closed]
  rfl

/-- A query to the compressed oracle is its own inverse. -/
theorem conjTranspose_queryOp : (queryOp σ s n)ᴴ = queryOp σ s n := by
  have twice (passes) : ((Query.add σ s).run (V := Word n) passes).Involutive := by
    intro u
    obtain ⟨z, y, T, cursor, rfl⟩ := Query.state_surjective u
    rw [Query.run_add, Query.run_add, add_add_cancel_right]
  have middle : ((Query.add σ s).op n)ᴴ = (Query.add σ s).op n :=
    conjTranspose_basisMap (twice fun _ x a => combine x a = 0).toPerm
  simp only [queryOp, conjTranspose_submatrix, Query.circuit, TestCircuit.op_append, TestCircuit.op_inv,
    TestCircuit.op_singleton, conjTranspose_mul, conjTranspose_conjTranspose, middle, Matrix.mul_assoc]

theorem tracks_queryOp : Tracks 1 (fun O => basisMap (trueQuery O)) (queryOp σ s n) := by
  have := Fintype.ofFinite (Point σ (Word n))
  refine fun φ => ⟨_, queryOp_repAll φ, .sum question (V := fun z O => basisMap (· + O.answer z)) ?_ ?_⟩
  · exact fun z O => .perm (trueQuery_involutive O).injective (add_left_injective _) fun _ => rfl
  · exact fun z => .respond z (fun O => basisMap_mulVec_of_involutive (add_add_cancel_right · _)) _

theorem compresses_queryOp : Compresses 1 (fun O => basisMap (trueQuery O)) (queryOp σ s n) where
  unitary O := isIsometry_basisMap (trueQuery_involutive O).injective
  unitary' := isUnitary_reindex (TestCircuit.isUnitary_op _) _
  forwards := tracks_queryOp
  backwards := by
    have involution (O : Oracle σ (Word n)) : (basisMap (trueQuery O))ᴴ = basisMap (trueQuery O) :=
      conjTranspose_basisMap (trueQuery_involutive O).toPerm
    simp only [involution, conjTranspose_queryOp]
    exact tracks_queryOp

/-! ## A whole circuit -/

/-- The registers of a circuit, and those of the compressed oracle. -/
abbrev split (σ : Shape) (s n : ℕ) (C W : Type) := (OracleCircuit.ownRegisters σ s C W).join (A := Word n)

variable [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]

/-- A query leaves the other registers of the circuit alone. -/
theorem compresses_query : Compresses 1 (fun O : Oracle σ (Word n) => basisMap O.ask)
    ((((Query.circuit σ s).place (OracleCircuit.queryRegisters σ s C W)).op n).submatrix
      (split σ s n C W) (split σ s n C W)) := by
  let registers := OracleCircuit.queryRegisters σ s C W
  refine .controlled (A := C × (W → Word n)) ((Equiv.prodComm _ _).trans (Placement.mk (.refl _) (.refl _)).join)
    (fun _ => compresses_queryOp) (fun _ O => ?_) fun own => ActsOn.of_submatrix ?_
  · exact .perm O.ask_involutive.injective (trueQuery_involutive O).injective fun _ => rfl
  have placed : ActsOn (((Query.circuit σ s).place registers).op n) (fun u => registers.join (u, own))
      ((Query.circuit σ s).op n) :=
    fun _ _ => TestCircuit.op_place_mulVec ..
  exact (placed.trans (.submatrix _ withMemory)).congr fun p => OracleCircuit.queryRegisters_join p.1.1 p.1.2 own p.2

theorem compresses_compress (s n : ℕ) : ∀ T : OracleCircuit σ C W,
    Compresses T.queries (T.op ·) (((T.compress s).op n).submatrix (split σ s n C W) (split σ s n C W))
  | [] => by
    rw [OracleCircuit.compress, List.flatMap_nil, TestCircuit.op_nil, submatrix_one_equiv]
    exact .one _
  | some S :: T => by
    rw [OracleCircuit.compress_step, TestCircuit.op_append, ← submatrix_mul_equiv _ _ _ (split σ s n C W),
      TestCircuit.op_place, Placement.op, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id,
      TestCircuit.op_singleton]
    exact ((compresses_compress s n T).mul (.const S.isUnitary_op 0)).mono (by simp [OracleCircuit.queries])
  | none :: T => by
    rw [OracleCircuit.compress_query, TestCircuit.op_append, ← submatrix_mul_equiv _ _ _ (split σ s n C W)]
    exact ((compresses_compress s n T).mul compresses_query).mono (by simp [OracleCircuit.queries])

end Compressed
end QuantumIdealCipher
