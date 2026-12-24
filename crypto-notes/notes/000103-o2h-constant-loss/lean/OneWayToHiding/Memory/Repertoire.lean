import OneWayToHiding.Memory.Slots
import OneWayToHiding.Memory.OtherGates

/-! # A block of her gates, chosen by an address

For each gate of the block we go through her whole repertoire, and the tables switch off all but one of its members. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m : ℕ} {Q α : Type} [Fintype Q] [DecidableEq Q]

/-- What she may apply: the three shapes, with her reflection and her array, and some other gates. -/
structure Repertoire (Q : Type) where
  slope : ℝ
  array : Access Q
  others : List SmallGate

def Repertoire.Has (R : Repertoire Q) (U : Op (Q → Bool)) : Prop :=
  Shape R.slope R.array U ∨ ∃ g ∈ R.others, ∃ w, U = onWires w g.matrix

/-- The operator of an operation that is not a query. -/
def unitaryOf (o : Operation a b Q) : Op (Q → Bool) := o.op (fun _ _ => false) fun _ _ => false

/-- The circuit makes no queries, and its operations and their inverses are in the repertoire. -/
def Repertoire.Plays (R : Repertoire Q) (C : Circuit a b Q) : Prop :=
  ∀ o ∈ C, (∀ O side, o.op O side = unitaryOf o) ∧ R.Has (unitaryOf o) ∧ R.Has (unitaryOf o)ᴴ

theorem Repertoire.Plays.inv {R : Repertoire Q} {C : Circuit a b Q} (h : R.Plays C) : R.Plays C.inv := fun o' mem => by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 mem)
  obtain ⟨op, forwards, backwards⟩ := h o ho
  rw [show unitaryOf o.inv = (unitaryOf o)ᴴ from o.op_inv _ _, conjTranspose_conjTranspose]
  exact ⟨fun O side => by rw [o.op_inv, op], backwards, forwards⟩

variable (R : Repertoire Q) (address : Address (Control m) α)

open Classical in
/-- Apply the operator that the address names, if it is one of the gates in the list or has one of the shapes. -/
def chosenAmong : List SmallGate → (α → Op (Q → Bool)) → Program a b (Q ⊕ Work a b m)
  | [], U => chosenGate R.slope R.array address U
  | g :: L, U => placeGate address g (fun A => if h : ∃ w, U A = onWires w g.matrix then some h.choose else none) ++
    chosenAmong L fun A => if ∃ w, U A = onWires w g.matrix then 1 else U A

/-- Apply the first `h` gates of the circuit that the address names. -/
def chosenCircuit : ℕ → (α → Circuit a b Q) → Program a b (Q ⊕ Work a b m)
  | 0, _ => []
  | h + 1, C => chosenAmong R address R.others (fun A => (C A).head?.elim 1 unitaryOf) ++ chosenCircuit h fun A => (C A).tail

variable {R address} (ignores : address.IgnoresFlag a) (O side : Oracle a b) (S : Set (Bits a)) (r : Registers a m)
  (ψ : Ket (Q → Bool))
include ignores

theorem chosenAmong_held {L : List SmallGate} (U : α → Op (Q → Bool))
    (has : { R with others := L }.Has (U (address.read r.control))) :
    (chosenAmong R address L U).op O side S *ᵥ held b r ψ = held b r (U (address.read r.control) *ᵥ ψ) := by
  induction L generalizing U ψ with
  | nil => exact chosenGate_held address O side S r ψ U (has.resolve_right (by simp))
  | cons g L ih =>
    rw [chosenAmong, Program.op_append, ← mulVec_mulVec, placeGate_held _ _ _ _ _ _ _ _ ignores]
    by_cases now : ∃ w, U (address.read r.control) = onWires w g.matrix
    · rw [ih _ _ (by rw [ite_eq_left now]; exact .inl .idle), dite_eq_left now, ite_eq_left now, one_mulVec, Option.elim_some, ← now.choose_spec]
    · rw [ih, dite_eq_right now, ite_eq_right now, Option.elim_none]
      rw [ite_eq_right now]
      exact has.imp_right fun ⟨g', mem, later⟩ => ⟨g', List.mem_of_ne_of_mem (fun e : g' = g => now (e ▸ later)) mem, later⟩

theorem chosenCircuit_held {h : ℕ} (C : α → Circuit a b Q) (short : (C (address.read r.control)).length ≤ h)
    (plays : R.Plays (C (address.read r.control))) :
    (chosenCircuit R address h C).op O side S *ᵥ held b r ψ = held b r ((C (address.read r.control)).op O side *ᵥ ψ) := by
  induction h generalizing C ψ with
  | zero => simp [chosenCircuit, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 short)]
  | succ h ih =>
    rw [chosenCircuit, Program.op_append, ← mulVec_mulVec, chosenAmong_held ignores,
      ih _ _ (by simp only [List.length_tail]; omega) fun o ho => plays o (List.mem_of_mem_tail ho)]
    all_goals generalize C (address.read r.control) = C at plays; rcases C with _ | ⟨o, C⟩
    · simp
    · simp [Circuit.op_cons, (plays o (.head _)).1]
    · exact .inl .idle
    · exact (plays o (.head _)).2.1

end OneWayToHiding.Memory
