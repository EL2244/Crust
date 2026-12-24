import Shared.Complexity.Machines.Basic

/-! Machines whose work tapes are stacks of bits, with any finite types of states and of stacks. A Turing machine
simulates each step in two, and its heads stay at the heights of the stacks. -/

namespace Complexity

/-- What happens to a stack in one step. -/
inductive StackOp
  | keep | pop | push (b : Bool)

def StackOp.apply : StackOp → List Bool → List Bool
  | .keep, l => l
  | .pop, l => l.tail
  | .push b, l => b :: l

structure StackMachine.Action (Q K : Type) where
  next : Option Q
  inputMove : Move := .stay
  op : K → StackOp := fun _ => .keep
  print : Option Bool := none

/-- A machine with a read-only input, stacks indexed by `K` and a write-only output. It sees the top of each stack. The
simulation `exists_machine` asks that `Q` and `K` be finite. -/
structure StackMachine (Q K : Type) where
  start : Q
  action : Q → Option Bool → (K → Option Bool) → StackMachine.Action Q K

namespace StackMachine

open TuringMachine (inputCell)

structure Config (Q K : Type) where
  state : Option Q
  inputHead : ℕ
  stack : K → List Bool
  output : List Bool

variable {Q K : Type} (S : StackMachine Q K)

def step (x : List Bool) : Config Q K → Config Q K
  | ⟨none, i, s, o⟩ => ⟨none, i, s, o⟩
  | ⟨some q, i, s, o⟩ =>
    let a := S.action q (inputCell x i) fun k => (s k).head?
    ⟨a.next, min (i + a.inputMove.offset).toNat (x.length + 1), fun k => (a.op k).apply (s k), o ++ a.print.toList⟩

def run (x : List Bool) (t : ℕ) : Config Q K := (S.step x)^[t] ⟨some S.start, 1, fun _ => [], []⟩

theorem run_succ (x : List Bool) (t : ℕ) : S.run x (t + 1) = S.step x (S.run x t) := Function.iterate_succ_apply' ..

/-! ## The simulation -/

/-- The tape holds the stack `l` in the cells `1, …, l.length`, with its top on the right, and the cell 0 is blank. -/
def Holds (tape : ℤ → Option Bool) (l : List Bool) : Prop := ∀ r, r <:+ l → tape r.length = r.head?

/-- In the first step the head goes to the new top. -/
def _root_.Complexity.StackOp.move : StackOp → Option Bool → Move
  | .push _, _ => .right
  | .pop, some _ => .left
  | _, _ => .stay

/-- In the second step it writes the pushed bit. -/
def _root_.Complexity.StackOp.pushed : StackOp → Option Bool
  | .push b => some b
  | _ => none

theorem move_eq (op : StackOp) (l : List Bool) : (l.length : ℤ) + (op.move l.head?).offset = (op.apply l).length := by
  cases op <;> cases l <;> simp [StackOp.move, StackOp.apply, Move.offset]

theorem Holds.apply {tape : ℤ → Option Bool} {l : List Bool} (h : Holds tape l) (op : StackOp) :
    Holds (fun i => if i = (op.apply l).length then op.pushed.or (tape (op.apply l).length) else tape i)
      (op.apply l) := by
  have same (j : ℤ) : (fun i => if i = j then (none : Option Bool).or (tape j) else tape i) = tape :=
    funext fun i => by split <;> simp [*]
  cases op with
  | keep => exact (same _).symm ▸ h
  | pop => exact (same _).symm ▸ fun r hr => h r (hr.trans (List.tail_suffix l))
  | push b =>
    intro r hr
    rcases List.suffix_cons_iff.1 hr with rfl | hr
    · simp [StackOp.apply, StackOp.pushed]
    · have := hr.length_le
      exact (ite_eq_right (by simp only [StackOp.apply, List.length_cons]; omega)).trans (h r hr)

variable {q m : ℕ} (eQ : Q ⊕ Option Q × (K → Option Bool) ≃ Fin q) (eK : K ≃ Fin m)

/-- The Turing machine, given numberings of its states and of the stacks. -/
@[reducible] def machine : TuringMachine where
  states := q
  tapes := m
  start := eQ (.inl S.start)
  action s i cells := (eQ.symm s).elim
    (fun s =>
      let a := S.action s i fun k => cells (eK k)
      ⟨some (eQ (.inr (a.next, fun k => (a.op k).pushed))), a.inputMove, cells,
        fun j => (a.op (eK.symm j)).move (cells j), a.print⟩)
    fun p => ⟨p.1.map fun s => eQ (.inl s), .stay, fun j => (p.2 (eK.symm j)).or (cells j), fun _ => .stay, none⟩

/-- The configuration `d` of the Turing machine stands for `c`. -/
structure Matches (c : Config Q K) (d : (S.machine eQ eK).Config) : Prop where
  state : d.state = c.state.map fun s => eQ (.inl s)
  inputHead : d.inputHead = c.inputHead
  head : d.head = fun j => ((c.stack (eK.symm j)).length : ℤ)
  tape : ∀ j, Holds (d.tape j) (c.stack (eK.symm j))
  output : d.output = c.output

variable {S eQ eK} in
theorem Matches.step {c : Config Q K} {d : (S.machine eQ eK).Config} (h : Matches S eQ eK c d) (x : List Bool) :
    Matches S eQ eK (S.step x c) ((S.machine eQ eK).step x ((S.machine eQ eK).step x d)) ∧
      ((S.machine eQ eK).step x d).head = fun j => (((S.step x c).stack (eK.symm j)).length : ℤ) := by
  obtain ⟨_ | s, i, st, o⟩ := c
  · have halted : d.state = none := h.state
    rw [TuringMachine.step_of_halted halted, TuringMachine.step_of_halted halted]
    exact ⟨h, h.head⟩
  obtain ⟨ds, di, tape, dh, dout⟩ := d
  obtain ⟨h₁, h₂, h₃, holds, h₄⟩ := h
  dsimp only at h₁ h₂ h₃ holds h₄
  subst h₁ h₂ h₃ h₄
  have top (j) : tape j (st (eK.symm j)).length = (st (eK.symm j)).head? := holds j _ (List.suffix_refl _)
  have top' (k) : tape (eK k) (st k).length = (st k).head? := by simpa using top (eK k)
  have same (j i) : (if i = ((st (eK.symm j)).length : ℤ) then (st (eK.symm j)).head? else tape j i) = tape j i := by
    split <;> simp [*]
  simp only [TuringMachine.step, Option.map_some, top, top', Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, same,
    move_eq, StackMachine.step]
  refine ⟨⟨rfl, ?_, ?_, fun j => (holds j).apply _, ?_⟩, trivial⟩
  · simp only [show Move.stay.offset = 0 from rfl]
    omega
  · simp [Move.offset]
  · simp

theorem matches_run (x : List Bool) (t : ℕ) : Matches S eQ eK (S.run x t) ((S.machine eQ eK).run x (2 * t)) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, fun j r hr => by rw [List.suffix_nil.1 hr]; rfl, rfl⟩
  | succ t ih => exact S.run_succ x t ▸ (ih.step x).1

/-- A Turing machine does what a stack machine does, in twice the time and in the same space. -/
theorem exists_machine [Finite Q] [Finite K] : ∃ M : TuringMachine,
    (∀ x y t, M.Outputs x y (2 * t) ↔ (S.run x t).state = none ∧ (S.run x t).output = y) ∧
    ∀ x s, (∀ t k, ((S.run x t).stack k).length ≤ s) → M.UsesSpace x s := by
  obtain ⟨q, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Q ⊕ Option Q × (K → Option Bool))
  obtain ⟨m, ⟨eK⟩⟩ := Finite.exists_equiv_fin K
  refine ⟨S.machine eQ eK, fun x y t => ?_, fun x s small u j => ?_⟩
  · have h := S.matches_run eQ eK x t
    rw [TuringMachine.Outputs, h.state, h.output, Option.map_eq_none_iff]
  · obtain ⟨t, rfl | rfl⟩ : ∃ t, u = 2 * t ∨ u = 2 * t + 1 := ⟨u / 2, by omega⟩
    · rw [(S.matches_run eQ eK x t).head]
      exact small t _
    · rw [TuringMachine.run_succ, ((S.matches_run eQ eK x t).step x).2, ← run_succ]
      exact small (t + 1) _

end StackMachine

end Complexity
