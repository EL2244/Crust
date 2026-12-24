import Shared.Complexity.Machines.Commands

/-!
# From stack programs to Turing machines

A stack program reads its input from left to right, keeps bits on stacks, and prints. A Turing machine carries it out in
as much space as the highest stack takes (`StackProgram.exists_machine`).
-/

namespace MatchingSDP.LogSpace

open Complexity TuringMachine

/-- While-programs with a stack of bits for each natural number. -/
inductive StackProgram
  /-- Move the input head to the right. -/
  | advance
  | print (b : Bool)
  /-- Look at the top of stack `k`, and push, pop or keep as `op` says. -/
  | change (k : ℕ) (op : Option Bool → StackOp)
  | seq (p q : StackProgram)
  /-- Repeat `p` as long as the input cell and the top of stack `k` pass the test. -/
  | loop (k : ℕ) (test : Option Bool → Option Bool → Bool) (p : StackProgram)

namespace StackProgram

/-- The position of the input head, the stacks, and what has been printed. -/
structure State where
  head : ℕ
  stack : ℕ → List Bool
  output : List Bool

/-- On the input `x`, the program leads from one state to another, and builds no stack higher than `h`. -/
inductive Runs (x : List Bool) (h : ℕ) : StackProgram → State → State → Prop
  | advance {i s o} : i ≤ x.length → Runs x h advance ⟨i, s, o⟩ ⟨i + 1, s, o⟩
  | print {i s o b} : Runs x h (print b) ⟨i, s, o⟩ ⟨i, s, o ++ [b]⟩
  | change {i s s' o k op} : s' = Function.update s k ((op (s k).head?).apply (s k)) → (s' k).length ≤ h →
      Runs x h (change k op) ⟨i, s, o⟩ ⟨i, s', o⟩
  | seq {p q a b c} : Runs x h p a b → Runs x h q b c → Runs x h (seq p q) a c
  | done {k test p a} : test (inputCell x a.head) (a.stack k).head? = false → Runs x h (loop k test p) a a
  | again {k test p a b c} : test (inputCell x a.head) (a.stack k).head? = true → Runs x h p a b →
      Runs x h (loop k test p) b c → Runs x h (loop k test p) a c

/-- The number of stacks that the program uses. -/
def width : StackProgram → ℕ
  | advance | print _ => 0
  | change k _ => k + 1
  | seq p q => max p.width q.width
  | loop k _ p => max (k + 1) p.width

/-- The places in the program, which become the states of the machine. -/
@[reducible] def Label : StackProgram → Type
  | advance | print _ | change _ _ => Unit
  | seq p q => p.Label ⊕ q.Label
  | loop _ _ p => Unit ⊕ p.Label

instance finite_label (p : StackProgram) : Finite p.Label := by
  induction p <;> infer_instance

/-- The place where the program starts. -/
def entry : (p : StackProgram) → p.Label
  | advance | print _ | change _ _ => ()
  | seq p _ => .inl p.entry
  | loop .. => .inl ()

variable {Q : Type} {w h : ℕ} {x : List Bool}

/-- The top of stack `k`, if the machine has such a stack. -/
def top (tops : Fin w → Option Bool) (k : ℕ) : Option Bool := if h : k < w then tops ⟨k, h⟩ else none

/-- What the machine does at each place. `state` names the places, and `exit` is where to go on afterwards. -/
def action (input : Option Bool) (tops : Fin w → Option Bool) :
    (p : StackProgram) → (state : p.Label → Q) → (exit : Option Q) → p.Label → StackMachine.Action Q (Fin w)
  | advance, _, exit, _ => { next := exit, inputMove := .right }
  | print b, _, exit, _ => { next := exit, print := some b }
  | change k op, _, exit, _ => { next := exit, op := fun j => if j.val = k then op (top tops k) else .keep }
  | seq p q, state, _, .inl l => p.action input tops (fun l => state (.inl l)) (some (state (.inr q.entry))) l
  | seq _ q, state, exit, .inr l => q.action input tops (fun l => state (.inr l)) exit l
  | loop k test p, state, exit, .inl _ => { next := if test input (top tops k) then state (.inr p.entry) else exit }
  | loop _ _ p, state, _, .inr l => p.action input tops (fun l => state (.inr l)) (some (state (.inl ()))) l

/-- The configuration of the machine that stands for a state of the program. -/
def State.config (a : State) (q : Option Q) : StackMachine.Config Q (Fin w) :=
  ⟨q, a.head, fun k => a.stack k, a.output⟩

/-- The input head is on the tape, and no stack is higher than `h`. -/
def State.Fits (a : State) (x : List Bool) (h : ℕ) : Prop := a.head ≤ x.length + 1 ∧ ∀ k, (a.stack k).length ≤ h

variable {p : StackProgram} {a b : State} {S : StackMachine Q (Fin w)}

theorem Runs.fits (run : Runs x h p a b) (fits : a.Fits x h) : b.Fits x h := by
  induction run <;> subst_vars <;> grind [State.Fits]

theorem stays_of_step {q q' : Option Q} (ha : a.Fits x h) (hb : b.Fits x h)
    (step : S.step x (a.config q) = b.config q') : S.Stays x h (a.config q) (b.config q') := by
  refine ⟨1, step, fun j hj k => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact ha.2 k
  · rw [Function.iterate_one, step]; exact hb.2 k

/-- A machine that contains the program follows its run. -/
theorem Runs.stays (run : Runs x h p a b) (fits : a.Fits x h) (wide : p.width ≤ w) (state : p.Label → Q)
    (exit : Option Q) (contains : ∀ l input tops, S.action (state l) input tops = p.action input tops state exit l) :
    S.Stays x h (a.config (some (state p.entry))) (b.config exit) := by
  induction run generalizing exit with
  | advance le =>
    refine stays_of_step fits ((Runs.advance le).fits fits) ?_
    simp [State.config, StackMachine.step, contains, action, Move.offset, StackOp.apply, le]
  | print =>
    refine stays_of_step fits fits ?_
    simpa [State.config, StackMachine.step, contains, action, Move.offset, StackOp.apply] using fits.1
  | change eq le =>
    refine stays_of_step fits ((Runs.change eq le).fits fits) ?_
    have head := fits.1
    simp only [State.config, StackMachine.step, contains, action, StackMachine.Config.mk.injEq]
    refine ⟨trivial, by simpa [Move.offset] using head, funext fun j => ?_, by simp⟩
    split_ifs with hj
    · subst hj; simp [eq, top]
    · simp [eq, hj, StackOp.apply]
  | seq first _ ih₁ ih₂ =>
    exact (ih₁ fits (max_le_iff.1 wide).1 _ _ fun l => contains (.inl l)).trans
      (ih₂ (first.fits fits) (max_le_iff.1 wide).2 _ _ fun l => contains (.inr l))
  | done fails =>
    have hk : _ < w := (max_le_iff.1 wide).1
    refine stays_of_step fits fits ?_
    simp [State.config, StackMachine.step, contains, entry, action, Move.offset, StackOp.apply, top, hk, fails, fits.1]
  | again passes first _ ih₁ ih₂ =>
    have hk : _ < w := (max_le_iff.1 wide).1
    refine ((stays_of_step fits fits ?_).trans (ih₁ fits (max_le_iff.1 wide).2 _ _ fun l => contains (.inr l))).trans
      (ih₂ (first.fits fits) wide _ _ contains)
    simp [State.config, StackMachine.step, contains, entry, action, Move.offset, StackOp.apply, top, hk, passes, fits.1]

/-- A Turing machine prints what the program prints, in as much space as the highest stack takes. -/
theorem exists_machine (p : StackProgram) : ∃ M : TuringMachine, ∀ x h b,
    Runs x h p ⟨1, fun _ => [], []⟩ b → ∃ t, M.Outputs x b.output t ∧ M.UsesSpace x h := by
  let S : StackMachine p.Label (Fin p.width) := ⟨p.entry, fun l input tops => p.action input tops id none l⟩
  obtain ⟨M, outputs, space⟩ := S.exists_machine
  refine ⟨M, fun x h b run => ?_⟩
  obtain ⟨t, last, low⟩ : ∃ t, S.run x t = b.config none ∧ ∀ u ≤ t, ∀ k, ((S.run x u).stack k).length ≤ h :=
    run.stays (S := S) (by simp [State.Fits]) le_rfl id none fun _ _ _ => rfl
  have halted (u : ℕ) (hu : t ≤ u) : S.run x u = S.run x t := by
    induction u, hu using Nat.le_induction with
    | base => rfl
    | succ u _ ih => rw [S.run_succ, ih, last]; rfl
  refine ⟨2 * t, (outputs ..).2 (last ▸ ⟨rfl, rfl⟩), space x h fun u => ?_⟩
  rcases le_total u t with hu | hu
  exacts [low u hu, halted u hu ▸ low t le_rfl]

end StackProgram

end MatchingSDP.LogSpace
