import QuantumIdealCipher.Gates.Calls
import QuantumIdealCipher.Gates.Circuits
import QuantumIdealCipher.Gates.Simulator
import QuantumIdealCipher.Square.SimulatorCircuit
import QuantumIdealCipher.Worlds.Realizations

/-! # A call of the simulator is an efficient operator

The compiled program is an efficient operator on its own registers. A call reads the caller's register as a request and
some words, and runs the program on these and on the simulator's memory. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
set_option synthInstance.maxSize 4096

namespace Sim

/-- The basis states of the simulator's memory. -/
abbrev Own (net : Network) (s L : ℕ) (S : Type) (n : ℕ) : Type :=
  OwnRegisters net.cipherShape (OwnControl net s L S) (OwnWords net s L) n

variable {net : Network} {s L n : ℕ} {S : Type}

/-- The caller's words and the memory make up the registers of the compiled program. -/
def machine : (net.roundShape.Port → Word n) × Own net s L S n ≃
    OwnRegisters net.cipherShape (OwnControl net s L S) (Machine.Words (Reg net s) L) n where
  toFun p := (p.2.1, Sum.elim (fun i => p.2.2 (.inl i))
    (Sum.elim (Sum.elim p.1 fun i => p.2.2 (.inr (.inl i))) fun i => p.2.2 (.inr (.inr i))))
  invFun u := (fun i => u.2 (.inr (.inl (.inl i))), u.1,
    Sum.elim (fun i => u.2 (.inl i)) (Sum.elim (fun i => u.2 (.inr (.inl (.inr i)))) fun i => u.2 (.inr (.inr i))))
  left_inv _ := Prod.ext rfl (Prod.ext rfl (funext fun i => by rcases i with _ | _ | _ <;> rfl))
  right_inv _ := Prod.ext rfl (funext fun i => by rcases i with _ | (_ | _) | _ <;> rfl)

/-- Setting the caller's words apart only renames the basis. -/
theorem op_place_callerApart [Fintype S] [DecidableEq S] (O : Oracle net.cipherShape (Word n))
    (T : OracleCircuit net.cipherShape (OwnControl net s L S) (Machine.Words (Reg net s) L)) (y x) :
    (T.place (callerApart net s L S)).op O (withCaller y.1 y.2) (withCaller x.1 x.2) =
      T.op O (machine y) (machine x) := by
  let put (u) := ((callerApart net s L S).withPort net.cipherShape).join (A := Word n) (u, (), Empty.elim)
  have apart (p : _ × Own net s L S n) : withCaller p.1 p.2 = put (machine p) :=
    Prod.ext rfl (funext fun i => by rcases i with _ | _ | _ | _ <;> rfl)
  have column : (fun u => ket (put (machine x)) (put u)) = ket (machine x) :=
    funext fun u => by simp only [ket_apply, put, Equiv.apply_eq_iff_eq, Prod.mk_left_inj]
  have acts :=
    OracleCircuit.actsOn_place (callerApart net s L S) O ((), Empty.elim) T (ket (put (machine x))) (machine y)
  rw [column, mulVec_ket, mulVec_ket] at acts
  rw [apart, apart]
  exact acts

end Sim

namespace Network.Realization
open Sim
variable {net : Network} {s L n : ℕ} {S : Type} [Fintype S] [DecidableEq S] (R : net.Realization n)
  (T : CircuitFamily net.cipherShape (OwnControl net s L S) (Machine.Words (Reg net s) L) net.roundShape.Request)
  (E : R.X' → R.Y')

/-- The query to the cipher `E`, on the registers of the port. -/
def query : Op (Registers net.cipherShape.Request net.cipherShape.Port n) :=
  (standardOracle E).submatrix R.cipher.registers.symm R.cipher.registers.symm

theorem isUnitary_query : IsUnitary (R.query E) := isUnitary_reindex (isUnitary_standardOracle E) _

/-- The caller's register and the memory, as control data and the registers of the compiled program. -/
def enter : (R.X × R.Y) × Own net s L S n ≃
    R.Z × OwnRegisters net.cipherShape (OwnControl net s L S) (Machine.Words (Reg net s) L) n :=
  ((R.rounds.registers.prodCongr (.refl _)).trans (.prodAssoc _ _ _)).trans ((Equiv.refl _).prodCongr machine)

/-- A call of the simulator whose circuit is `T`, with queries to any function `E`. -/
def call : Op ((R.X × R.Y) × Own net s L S n) :=
  of fun y x => T.unitary (R.query E) ((R.enter y).map R.request id) ((R.enter x).map R.request id)

variable {R} (injective : R.request.Injective)
include injective

theorem isUnitary_call : IsUnitary (R.call T E) := by
  obtain ⟨U, unitary, same⟩ := T.exists_controlled (R.isUnitary_query E)
  have renamed : R.call T E = (controlled fun z => U (R.request z)).submatrix R.enter R.enter := by
    rw [call, same]
    exact Matrix.ext fun _ _ => if_congr injective.eq_iff rfl rfl
  rw [renamed]
  exact isUnitary_reindex (isIsometry_controlled fun _ => unitary _) _

variable {T E} in
/-- The number of the round and the key are only read. -/
theorem same_request {y x} (ne : R.call T E y x ≠ 0) : (R.rounds.registers y.1).1 = (R.rounds.registers x.1).1 :=
  injective (T.eq_of_unitary_ne_zero (R.isUnitary_query E) ne)

/-- With queries to an ideal cipher, this is the call that was analyzed. -/
theorem call_cipher (O : Oracle net.cipherShape (Word n)) :
    R.call T (R.cipher.function O) = (callWith O fun z => (T.given (R.request z)).place (callerApart ..)).submatrix
      (R.rounds.registers.prodCongr (.refl _)) (R.rounds.registers.prodCongr (.refl _)) := by
  have replies : R.query (R.cipher.function O) = basisMap fun p => (p.1, O.reply p.1 p.2) := by
    refine Matrix.ext fun _ _ => if_congr ?_ rfl rfl
    rw [Equiv.symm_apply_eq, R.cipher.reply, Equiv.apply_symm_apply]
    rfl
  rw [call, replies]
  ext y x
  refine (congrFun₂ (T.unitary_eq O) _ _).trans (if_congr injective.eq_iff ?_ rfl)
  exact (op_place_callerApart O _ (_, y.2) (_, x.2)).symm

end Network.Realization

/-! ## In polynomial time -/

variable {α : Type} {e : α → Complexity.Tree} {net : α → Network} [∀ a, Coded (net a).Key] {s L n : α → ℕ}

namespace Sim
variable {S : α → Type} [∀ a, Coded (S a)] (hnet : PNetwork e net) (hs : PTime e s) (hL : PTime e L)
include hnet hs hL

theorem embeds_machine : PEmbedding e fun a => machine (net := net a) (s := s a) (L := L a) (S := S a) (n := n a) := by
  refine .of_inverse (fun _ => machine.symm) (fun _ => machine.left_inv) ?_ ?_
  all_goals
    simp only [machine, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    ptime

theorem stored_own (hS : Stored e S) (hn : PTime e n) : Stored e fun a => Own (net a) (s a) (L a) (S a) (n a) := by
  have control := stored_control hnet hs
  have words := listed_reg hnet hs
  ptime

end Sim

variable (R : ∀ a, (net a).Realization (n a)) [∀ a, Coded (R a).Z] [∀ a, Coded (R a).X] [∀ a, Coded (R a).Y]
  [∀ a, Layout (R a).X] [∀ a, Layout (R a).Y] [∀ a, Layout (R a).X'] [∀ a, Layout (R a).Y']

variable (e) in
/-- The queries of a construction are translated into those of its network in polynomial time. The simulator may present
the cipher `E` to the network as `adapt E`. -/
structure PRealization (adapt : ∀ a, ((R a).X' → (R a).Y') → (R a).X' → (R a).Y') (fixed : α → ℕ) : Prop where
  network : PNetwork e net
  bits : PTime e n
  layout : CallLayout e (fun a => (R a).X × (R a).Y) (fun a => (R a).X') (fun a => (R a).Y') fixed
  requests : PEmbedding e fun a => (R a).request
  registers : PEmbedding e fun a => (R a).rounds.registers
  /-- The bits that a call must not change are control data. -/
  sameStart : ∀ a y x, ((R a).rounds.registers y).1 = ((R a).rounds.registers x).1 →
    SameStart (fixed a) (Layout.bits y) (Layout.bits x)
  /-- A query to `adapt E` takes one query to `E`. The further parameter is the number of the step in a circuit. -/
  query : EfficientOp (ext e fun _ => ℕ) (fun _ E => queryGate E) True (fun p E => (R p.1).query (adapt p.1 E))
    fun _ => 1

namespace PRealization
open Sim
variable {R} {adapt : ∀ a, ((R a).X' → (R a).Y') → (R a).X' → (R a).Y'} {fixed : α → ℕ}
  (h : PRealization e R adapt fixed)
include h

theorem keepsStart_call {a : α} {s L : ℕ} {S : Type} [Fintype S] [DecidableEq S] (T E) :
    KeepsStart (fixed a) ((R a).call (s := s) (L := L) (S := S) T E) :=
  fun _ _ ne => h.sameStart a _ _ (Network.Realization.same_request (h.requests.injective a) ne)

/-- **The calls are efficient**, for some circuit `T` that implements the simulator with a stack of size `N`. -/
theorem exists_efficient (hs : PTime e s) (hL : PTime e L) :
    ∃ (N : α → ℕ) (T : ∀ a, Machine.Circuit _ _ _ (L a) (N a) (N a) _), PTime e N ∧
      (∀ a, (simulator (net a) (s a)).Implemented 0 (T a)) ∧
      EfficientOp e (fun _ E => queryGate E) True (fun a E => (R a).call (T a) (adapt a E)) fun a => (T a).queries := by
  have hnet := h.network
  obtain ⟨N, T, hN, implemented, efficient⟩ := (pprogram_simulator hnet hs).exists_efficient
    (σ := fun a => (net a).cipherShape) (O := fun _ E => queryGate E) (A := fun a E => (R a).query (adapt a E))
    (x₀ := fun a => (false, ⟨0, Nat.pos_of_neZero _⟩, default))
    (c₀ := fun a =>
      ((fun _ => none, fun _ => 0), (fun _ => none, fun _ => 0), none, fun _ => none, fun _ => false, fun _ => false))
    hnet.cipherShape (by ptime) (stored_control hnet hs) (listed_reg hnet hs) h.bits (by ptime) (by ptime) h.query hL
  have stack : Stored e fun a => Machine.Stack (N a) (N a) := by ptime
  have stored := h.layout.caller.stored.prod (stored_own hnet hs hL stack h.bits)
  have enters := (h.registers.beside.trans
    (embeds_machine (S := fun a => Machine.Stack (N a) (N a)) (n := n) hnet hs hL).on_last_two).trans h.requests.beside
  refine ⟨N, T, hN, implemented,
    efficient.restrict enters enters stored stored (fun _ _ _ _ => rfl) fun a E u x ne => ?_⟩
  -- The program does not change the request, so it leaves a value of the caller's register.
  refine ⟨(R a).enter.symm (((R a).enter x).1, u.2), ?_⟩
  change ((R a).enter ((R a).enter.symm _)).map (R a).request id = u
  rw [Equiv.apply_symm_apply]
  exact Prod.ext ((T a).eq_of_unitary_ne_zero ((R a).isUnitary_query _) ne).symm rfl

end PRealization
end QuantumIdealCipher
