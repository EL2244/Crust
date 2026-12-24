import SizeDepth.Basic
import Shared.Complexity.Timed.Machine

/-! Alternating automata that work on stacks of bits. An alternating Turing machine simulates them step for step. -/

noncomputable section

namespace SizeDepth

open Complexity Timed

/-- An alternating automaton with states `Q`, which sees the tops of the stacks `K`. -/
structure Automaton (Q : Type*) (K : Type) where
  kind : Q → StateKind
  op : Q → (K → Option Bool) → K → StackOp
  next : Q → (K → Option Bool) → (choice : Bool) → Q

namespace Automaton

variable {Q : Type*} {K : Type} (A : Automaton Q K)

/-- From the state `q` and the stacks `s`, all paths halt within `n` steps, and the automaton accepts if and only if `P`. -/
inductive Decides : (q : Q) → (s : Store K) → (P : Prop) → (n : ℕ) → Prop
  | halt {q s P n} (accept : Bool) : A.kind q = cond accept .accepting .rejecting → (accept ↔ P) → Decides q s P n
  | step {q s P n} {P' : Bool → Prop} : (∀ b, Decides (A.next q (tops s) b) (applyOps (A.op q (tops s)) s) (P' b) n) →
    ((A.kind q).verdict P' ↔ P) → Decides q s P (n + 1)

variable {A} in
theorem Decides.mono {q s P m n} (h : A.Decides q s P m) (le : m ≤ n) : A.Decides q s P n := by
  induction h generalizing n with
  | halt accept kind iff => exact .halt accept kind iff
  | step _ iff ih =>
    obtain _ | n := n
    · omega
    · exact .step (fun b => ih b (by omega)) iff

variable [DecidableEq K] {states tapes : ℕ} (eQ : Q × (K → Option Bool) ≃ Fin states) (eK : K ≃ Fin tapes) (inp : K) (q₀ : Q)

/-- The move of the Turing machine, when the stacks on its tapes have the tops `own`. Each head goes to the new top. A pushed
bit is kept in the state until the head is there to write it. -/
def move (q : Q) (cell : Option Bool) (own : K → Option Bool) (choice : Bool) : AlternatingMachine.Action states tapes :=
  let op := A.op q (view inp cell own)
  { next := eQ (A.next q (view inp cell own) choice, fun k => (op k).pushed)
    inputMove := advance (op inp) (own inp)
    write := fun j => own (eK.symm j)
    move := fun j => (op (eK.symm j)).move (own (eK.symm j)) }

/-- The Turing machine. Its input tape serves as the bottom of the stack `inp`. -/
@[reducible] def machine : AlternatingMachine where
  states := states
  tapes := tapes
  start := eQ (q₀, fun _ => none)
  kind q := A.kind (eQ.symm q).1
  action q cell cells := A.move eQ eK inp (eQ.symm q).1 cell fun k => ((eQ.symm q).2 k).or (cells (eK k))

/-- The configuration `c` stands for the state `q` and the stacks `s`. -/
def Matches (x : List Bool) (q : Q) (s : Store K) (c : (A.machine eQ eK inp q₀).Config) : Prop :=
  ∃ (u : Store K) (pushed : K → Option Bool), c.state = eQ (q, pushed) ∧ Reads inp x c.inputHead u s ∧
    (∀ k, c.head (eK k) = (u k).length) ∧ ∀ k, StackMachine.Holds
      (fun i => if i = (u k).length then (pushed k).or (c.tape (eK k) (u k).length) else c.tape (eK k) i) (u k)

variable {A eQ eK inp q₀} {x : List Bool} {q : Q} {s : Store K} {c : (A.machine eQ eK inp q₀).Config}

theorem Matches.kind (h : Matches A eQ eK inp q₀ x q s c) : (A.machine eQ eK inp q₀).kind c.state = A.kind q := by
  obtain ⟨_, _, state, -⟩ := h
  simp [state]

theorem Matches.step (h : Matches A eQ eK inp q₀ x q s c) (b : Bool) :
    Matches A eQ eK inp q₀ x (A.next q (tops s) b) (applyOps (A.op q (tops s)) s) ((A.machine eQ eK inp q₀).step x c b) := by
  obtain ⟨u, pushed, state, reads, head, holds⟩ := h
  have top (k) : (pushed k).or (c.tape (eK k) (u k).length) = tops u k := by
    simpa [tops] using holds k _ (List.suffix_refl _)
  simp only [top] at holds
  refine ⟨applyOps (A.op q (tops s)) u, fun k => (A.op q (tops s) k).pushed, ?_⟩
  simp only [AlternatingMachine.step, move, state, Equiv.symm_apply_apply, head, top, reads.view_eq, true_and]
  exact ⟨reads.step _, fun k => StackMachine.move_eq .., fun k => (holds k).apply _⟩

theorem Decides.machine {P n} (h : A.Decides q s P n) (hc : Matches A eQ eK inp q₀ x q s c) :
    (A.machine eQ eK inp q₀).HaltsWithin x c n ∧ ((A.machine eQ eK inp q₀).Accepts x c ↔ P) := by
  induction h generalizing c with
  | halt accept kind iff =>
    refine ⟨.halted ?_, ?_⟩
    · rw [hc.kind, kind]
      cases accept <;> simp
    · rw [AlternatingMachine.accepts_iff, hc.kind, kind, ← iff]
      cases accept <;> simp [StateKind.verdict]
  | step _ iff ih =>
    refine ⟨.step fun b => (ih b (hc.step b)).1, ?_⟩
    rw [AlternatingMachine.accepts_iff, hc.kind, ← iff, funext fun b => propext (ih b (hc.step b)).2]

variable (A) in
/-- An alternating Turing machine does what a finite automaton with finitely many stacks does, in the same time. -/
theorem exists_machine [Finite Q] [Finite K] (inp : K) (q₀ : Q) : ∃ Z : AlternatingMachine, ∀ x P n,
    A.Decides q₀ (initial inp x) P n → Z.HaltsWithin x Z.initial n ∧ (Z.Accepts x Z.initial ↔ P) := by
  obtain ⟨_, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Q × (K → Option Bool))
  obtain ⟨_, ⟨eK⟩⟩ := Finite.exists_equiv_fin K
  exact ⟨A.machine eQ eK inp q₀, fun x P n h => h.machine
    ⟨fun _ => [], fun _ => none, rfl, .initial inp x, fun _ => rfl, fun _ r hr => by rw [List.suffix_nil.1 hr]; rfl⟩⟩

end Automaton

end SizeDepth
