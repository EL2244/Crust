import QuantumIdealCipher.Worlds.RealWorld
import QuantumIdealCipher.Worlds.IdealWorld
import QuantumIdealCipher.Worlds.Calls

/-! # Compressing the oracle of a world changes little

The distinguisher and the world together are one algorithm with queries to the world's oracle, so soundness applies to
them (`abs_sub_served_le`). The table also stays in the uniform superposition of all its layouts (`Shuffled.serve`),
which gives the symmetry that the theorem on symbolic execution asks for. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed
open scoped Kronecker
set_option synthInstance.maxSize 2048
variable {σ : Shape} {s n t : ℕ} {Q Z P C W : Type}

/-! ## The registers, and their first state -/

/-- The registers that a circuit with queries keeps between calls. -/
abbrev OwnRegisters (σ : Shape) (C W : Type) (n : ℕ) : Type := Registers (σ.Request × C) (σ.Port ⊕ W) n

/-- A query and the circuit's own registers are the control data of the query and all the registers of the circuit. -/
def callerEquiv : Registers Z P n × OwnRegisters σ C W n ≃ Z × OwnRegisters σ C (P ⊕ W) n where
  toFun a := (a.1.1, withCaller a.1.2 a.2)
  invFun a := ((a.1, fun i => a.2.2 (.inr (.inl i))), a.2.1, fun i => a.2.2 (Sum.map id .inr i))
  left_inv a := Prod.ext rfl (Prod.ext rfl (funext (by rintro (_ | _) <;> rfl)))
  right_inv a := Prod.ext rfl (Prod.ext rfl (funext (by rintro (_ | _ | _) <;> rfl)))

/-- The circuit's own registers, with the register of `relay` blank. -/
def blankRequest (m : OwnRegisters σ C W n) : OwnRegisters σ (C × σ.Request) W n := ((m.1.1, m.1.2, default), m.2)

theorem blankRequest_injective : Function.Injective (blankRequest (σ := σ) (C := C) (W := W) (n := n)) :=
  Function.LeftInverse.injective (g := fun m => ((m.1.1, m.1.2.1), m.2)) fun _ => rfl

/-- The initial state of a world: that of its circuit, and an empty table. -/
def serverStart (s : ℕ) (start : Ket (OwnRegisters σ C W n)) :
    Ket (Registers (ServerControl σ s C) (ServerWords σ s W) n) := fun m =>
  (if m.1.1.2.2 = default then start ((m.1.1.1, m.1.1.2.1), fun i => m.2 (.inl i)) else 0) *
    emptyTable σ s n (m.1.2, fun i => m.2 (.inr i))

/-- A joint state of a query and a world, in which the table has at most `k` entries and is in the uniform superposition
of all tables with the same content. -/
def Shuffled (k : ℕ) (ψ : Ket (Q × Registers ((σ.Request × C) × Hidden σ s) (ServerWords σ s W) n)) : Prop :=
  ∃ φ : Q × OwnRegisters σ C W n → SetState σ n, AtMost k φ ∧
    ∀ a m, ψ (a, m) = rep (φ (a, m.1.1, fun i => m.2 (.inl i))) (m.1.2, fun i => m.2 (.inr i))

variable [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype C]
  [DecidableEq C] [Fintype W] [DecidableEq W]

theorem serverStart_eq_tensor (start : Ket (OwnRegisters σ C W n)) :
    serverStart s start = tensor (basisMap blankRequest *ᵥ start) (emptyTable σ s n) ∘ (split σ s n _ W).symm := by
  ext ⟨⟨⟨request, c, kept⟩, hidden⟩, x⟩
  refine congrArg (· * _) ?_
  split_ifs with blank
  · obtain rfl : kept = default := blank
    exact (basisMap_mulVec_image blankRequest_injective start _).symm
  · refine (Finset.sum_eq_zero fun m _ => mul_eq_zero_of_left (ite_eq_right fun eq => ?_) _).symm
    exact blank (congrArg (·.1.2.2) eq)

/-! ## One call -/

/-- The operator that answers a query by running a circuit with the oracle `O`. -/
def callWith (O : Oracle σ (Word n)) (T : Z → OracleCircuit σ C (P ⊕ W)) :
    Op (Registers Z P n × OwnRegisters σ C W n) :=
  (controlled fun z => (T z).op O).submatrix callerEquiv callerEquiv

theorem actsOn_callWith (O : Oracle σ (Word n)) (T : Z → OracleCircuit σ C (P ⊕ W)) (z : Z) :
    ActsOn (callWith O T) (fun u => callerEquiv.symm (z, u)) ((T z).op O) :=
  (ActsOn.reindex _ callerEquiv).trans (.controlled (fun z => (T z).op O) z)

theorem serves_serve (s n : ℕ) (T : Z → OracleCircuit σ C (P ⊕ W)) (queries : ∀ z, (T z).queries ≤ t) :
    Serves (split σ s n C W) t (callWith · T) (callOp n fun z => (T z).serve s) := by
  refine Compresses.controlled callerEquiv.symm (fun z => (compresses_compress s n (T z)).mono (queries z))
    (fun z O => actsOn_callWith O T z) fun z => ActsOn.of_submatrix ?_
  have call : ActsOn (callOp n fun z => (T z).serve s) (fun u => callEquiv.symm (z, u)) (((T z).serve s).op n) := by
    intro ψ u
    rw [callOp_mulVec, Function.comp_apply, Equiv.apply_symm_apply, controlled_mulVec]
    rfl
  have placed : ActsOn (((T z).serve s).op n) (fun u => (callerFirst σ s _ P W).join (u, (), Empty.elim))
      (((T z).compress s).op n) :=
    fun ψ u => TestCircuit.op_place_mulVec ..
  refine ((call.trans placed).trans (.submatrix _ (split σ s n C (P ⊕ W)))).congr fun p => ?_
  exact Prod.ext rfl (Prod.ext rfl (funext (by rintro ((_ | _) | _) <;> rfl)))

theorem isUnitary_callWith (O : Oracle σ (Word n)) (T : Z → OracleCircuit σ C (P ⊕ W)) : IsUnitary (callWith O T) :=
  Compresses.unitary (serves_serve 0 n T fun z => Finset.le_sup (f := fun z => (T z).queries) (Finset.mem_univ z)) O

theorem Shuffled.serve {k : ℕ}
    {ψ : Ket (Registers Z P n × Registers ((σ.Request × C) × Hidden σ s) (ServerWords σ s W) n)} (h : Shuffled k ψ)
    (T : Z → OracleCircuit σ C (P ⊕ W)) (queries : ∀ z, (T z).queries ≤ t) :
    Shuffled (k + t) (callOp n (fun z => (T z).serve s) *ᵥ ψ) := by
  obtain ⟨φ, small, represented⟩ := h
  obtain ⟨φ', run, follows⟩ := Compresses.forwards (serves_serve s n T queries) φ
  refine ⟨φ', follows.size k small, fun a m => ?_⟩
  obtain ⟨⟨own, table⟩, rfl⟩ := (split σ s n C W).surjective m
  refine (ActsOn.submatrix _ (regroup (split σ s n C W) _) ψ ((a, own), table)).trans ?_
  refine Eq.trans ?_ (congrFun run ((a, own), table))
  exact congrFun (congrArg _ (funext fun p => represented _ _)) _

/-! ## A whole run -/

/-- Let the world `S O` be, up to names, the world that runs the circuits `T` and `T'` with the oracle `O`. For a random
`O`, it is close to the world that runs them with the compressed oracle. -/
theorem abs_sub_served_le {Z' P' : Type} [Fintype Z'] [DecidableEq Z'] [Fintype P'] [DecidableEq P']
    {T : Z → OracleCircuit σ (C × σ.Request) (P ⊕ W)} {T' : Z' → OracleCircuit σ (C × σ.Request) (P' ⊕ W)}
    (queries : ∀ z, (T z).queries ≤ t) (queries' : ∀ z, (T' z).queries ≤ t)
    {start : Ket (OwnRegisters σ C W n)} (state : IsState start) (e : Q ≃ Registers Z P n ⊕ Registers Z' P' n)
    {S : Oracle σ (Word n) → StatefulOracle Q} (valid : ∀ O, (S O).IsValid)
    (same : ∀ O, ∃ ι : (S O).Memory → OwnRegisters σ C W n, ι.Injective ∧ (∀ m, start (ι m) = (S O).start m) ∧
      ∀ j, ActsOn (eitherCall (callWith O T) (callWith O T')) (Prod.map e fun m => blankRequest (ι m)) ((S O).call j))
    (D : QueryAlgorithm Q Bool) (room : 2 * (D.queries * t) ≤ s) :
    |(unif (Oracle σ (Word n))).ex (fun O => D.probAgainst (S O) (· = true)) -
      (renamed D e).probAgainst
        ((World.mk (fun z => (T z).serve s) fun z => (T' z).serve s).oracle (serverStart s start)) (· = true)| ≤
      s * queryError σ s n := by
  have call := (serves_serve s n T queries).either (serves_serve s n T' queries')
  have run := Serves.evolve (q := D.queries) fun j _ =>
    (Serves.const ((renamed D e).step_isUnitary j) 0).mul (call.onOuter (W := D.Work))
  rw [zero_add] at run
  have state' := (isIsometry_basisMap blankRequest_injective).isState_mulVec state
  have byCircuits (O) : D.probAgainst (S O) (· = true) = (renamed D e).probAgainst
      ⟨_, basisMap blankRequest *ᵥ start, fun _ => eitherCall (callWith O T) (callWith O T')⟩ (· = true) := by
    obtain ⟨ι, injective, starts, acts⟩ := same O
    refine (probAgainst_renamed D e (valid O) ?_ (blankRequest_injective.comp injective) ?_ acts _).symm
    · exact ⟨state', fun _ => Compresses.unitary call O⟩
    · exact fun m => (basisMap_mulVec_image blankRequest_injective _ _).trans (starts m)
  rw [Law.ex_congr _ byCircuits, serverStart_eq_tensor]
  exact run.sound room (renamed D e).start_isState state' ((renamed D e).output · = true)

end QuantumIdealCipher
