import Shared.Complexity.Machines.Commands

/-!
# Structured programs on stacks of bits

A program has stacks of bits, a head on the input, and an output. A Turing machine carries it out in the space that its stacks
take.
-/

namespace MonotoneMatching

open Complexity Function
open TuringMachine (inputCell)

/-- One step changes a stack, moves the input head and may print a bit. -/
structure Instruction (K : Type) where
  stack : K
  op : StackOp := .keep
  move : Move := .stay
  print : Option Bool := none

/-- A test sees the cell under the input head and the top of one stack. -/
structure Test (K : Type) where
  stack : K
  passes : (cell top : Option Bool) → Bool

/-- Programs whose stacks are indexed by `K`. -/
inductive Program (K : Type)
  | act (a : Instruction K)
  | seq (c d : Program K)
  | ifElse (t : Test K) (c d : Program K)
  | whileDo (t : Test K) (c : Program K)

@[inherit_doc Program] scoped infixr:30 " ⨾ " => Program.seq

namespace Program

/-- The position of the input head, the stacks, and what has been printed. -/
@[ext] structure State (K : Type) where
  head : ℕ
  stack : K → List Bool
  output : List Bool

variable {K Q : Type}

/-- The outcome of a test on the input `x`. -/
def State.test (s : State K) (x : List Bool) (t : Test K) : Bool := t.passes (inputCell x s.head) (s.stack t.stack).head?

/-- The effect of an instruction on the input `x`. -/
def State.act [DecidableEq K] (s : State K) (x : List Bool) (a : Instruction K) : State K where
  head := min (s.head + a.move.offset).toNat (x.length + 1)
  stack := update s.stack a.stack (a.op.apply (s.stack a.stack))
  output := s.output ++ a.print.toList

/-- On the input `x`, the program leads from one state to another, and makes no stack higher than `h`. -/
inductive Runs [DecidableEq K] (x : List Bool) (h : ℕ) : Program K → State K → State K → Prop
  | act {a s} : (a.op.apply (s.stack a.stack)).length ≤ h → Runs x h (act a) s (s.act x a)
  | seq {c d s s' s''} : Runs x h c s s' → Runs x h d s' s'' → Runs x h (c ⨾ d) s s''
  | yes {t c d s s'} : s.test x t = true → Runs x h c s s' → Runs x h (ifElse t c d) s s'
  | no {t c d s s'} : s.test x t = false → Runs x h d s s' → Runs x h (ifElse t c d) s s'
  | done {t c s} : s.test x t = false → Runs x h (whileDo t c) s s
  | again {t c s s' s''} : s.test x t = true → Runs x h c s s' → Runs x h (whileDo t c) s' s'' → Runs x h (whileDo t c) s s''

/-! ## The flowchart of a program -/

/-- A box of a flowchart has an instruction, and chooses the next box by the input cell and the top of its stack. -/
structure Box (K Q : Type) extends Instruction K where
  next : (cell top : Option Bool) → Option Q

/-- The box that branches on a test. -/
def Box.branch (t : Test K) (yes no : Option Q) : Box K Q :=
  { stack := t.stack, next := fun cell top => bif t.passes cell top then yes else no }

/-- The places in a program. -/
def Label : Program K → Type
  | act _ => Unit
  | seq c d => c.Label ⊕ d.Label
  | ifElse _ c d => Option (c.Label ⊕ d.Label)
  | whileDo _ c => Option c.Label

instance (c : Program K) : Finite c.Label := by induction c <;> unfold Label <;> infer_instance

/-- The place where a program starts. -/
def entry : (c : Program K) → c.Label
  | act _ => ()
  | seq c _ => .inl c.entry
  | ifElse .. | whileDo .. => none

/-- The boxes of a program, as part of a flowchart in which `name` names its places and `exit` comes after it. -/
def boxes : (c : Program K) → (name : c.Label → Q) → (exit : Option Q) → c.Label → Box K Q
  | act a, _, exit, _ => ⟨a, fun _ _ => exit⟩
  | seq c d, name, _, .inl l => c.boxes (fun l => name (.inl l)) (name (.inr d.entry)) l
  | seq _ d, name, exit, .inr l => d.boxes (fun l => name (.inr l)) exit l
  | ifElse t c d, name, _, none => .branch t (name (some (.inl c.entry))) (name (some (.inr d.entry)))
  | ifElse _ c _, name, exit, some (.inl l) => c.boxes (fun l => name (some (.inl l))) exit l
  | ifElse _ _ d, name, exit, some (.inr l) => d.boxes (fun l => name (some (.inr l))) exit l
  | whileDo t c, name, exit, none => .branch t (name (some c.entry)) exit
  | whileDo _ c, name, _, some l => c.boxes (fun l => name (some l)) (name none) l

/-! ## The machine of a flowchart -/

variable [DecidableEq K] (chart : Q → Box K Q) {x : List Bool} {h : ℕ} {s s' : State K}

/-- The machine keeps for each box a copy of the stack of that box, so that it needs only finitely many stacks. -/
def machine (start : Q) : StackMachine Q Q where
  start := start
  action q cell tops :=
    { next := (chart q).next cell (tops q)
      inputMove := (chart q).move
      op := fun q' => if (chart q').stack = (chart q).stack then (chart q).op else .keep
      print := (chart q).print }

/-- The configuration of the machine at the box `q`. -/
def config (q : Option Q) (s : State K) : StackMachine.Config Q Q := ⟨q, s.head, fun q => s.stack (chart q).stack, s.output⟩

theorem step_config (start q : Q) : (machine chart start).step x (config chart q s) =
    config chart ((chart q).next (inputCell x s.head) (s.stack (chart q).stack).head?) (s.act x (chart q).toInstruction) := by
  simp only [StackMachine.step, config, machine, State.act, StackMachine.Config.mk.injEq, true_and, and_true]
  funext q'
  by_cases same : (chart q').stack = (chart q).stack
  · simp [same]
  · simp [same, StackOp.apply]

/-- The head is on the input tape, and no stack is higher than `h`. -/
def State.Fits (s : State K) (x : List Bool) (h : ℕ) : Prop := s.head ≤ x.length + 1 ∧ ∀ k, (s.stack k).length ≤ h

theorem Runs.fits {c : Program K} (run : Runs x h c s s') (fits : s.Fits x h) : s'.Fits x h := by
  induction run with
  | act low =>
    refine ⟨min_le_right _ _, fun k => ?_⟩
    simp only [State.act, update_apply]
    split
    exacts [low, fits.2 k]
  | seq _ _ first second | again _ _ _ first second => exact second (first fits)
  | yes _ _ ih | no _ _ ih => exact ih fits
  | done => exact fits

variable {chart} {start : Q}

theorem stays_of_step {q q' : Option Q} (step : (machine chart start).step x (config chart q s) = config chart q' s')
    (fits : s.Fits x h) (fits' : s'.Fits x h) : (machine chart start).Stays x h (config chart q s) (config chart q' s') := by
  refine ⟨1, step, fun j hj i => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact fits.2 _
  · rw [iterate_one, step]
    exact fits'.2 _

theorem stays_branch {q : Q} {t : Test K} {yes no : Option Q} {b : Bool} (box : chart q = .branch t yes no)
    (outcome : s.test x t = b) (fits : s.Fits x h) :
    (machine chart start).Stays x h (config chart q s) (config chart (bif b then yes else no) s) := by
  have unchanged : s.act x { stack := t.stack } = s := by
    simp [State.act, StackOp.apply, Move.offset, fits.1]
  refine stays_of_step ?_ fits fits
  rw [step_config, box, ← outcome]
  exact congrArg _ unchanged

/-- The machine of a flowchart follows the run of any program that is part of the flowchart. -/
theorem Runs.stays {c : Program K} (run : Runs x h c s s') (fits : s.Fits x h) (name : c.Label → Q) (exit : Option Q)
    (part : ∀ l, chart (name l) = c.boxes name exit l) :
    (machine chart start).Stays x h (config chart (name c.entry) s) (config chart exit s') := by
  induction run generalizing exit with
  | act low => exact stays_of_step (by rw [step_config, part]; rfl) fits ((Runs.act low).fits fits)
  | seq run _ first second =>
    exact (first fits (fun l => name (.inl l)) _ fun l => part (.inl l)).trans
      (second (run.fits fits) (fun l => name (.inr l)) exit fun l => part (.inr l))
  | yes outcome _ ih =>
    exact (stays_branch (part none) outcome fits).trans
      (ih fits (fun l => name (some (.inl l))) exit fun l => part (some (.inl l)))
  | no outcome _ ih =>
    exact (stays_branch (part none) outcome fits).trans
      (ih fits (fun l => name (some (.inr l))) exit fun l => part (some (.inr l)))
  | done outcome => exact stays_branch (part none) outcome fits
  | again outcome run _ body rest =>
    exact ((stays_branch (part none) outcome fits).trans (body fits (fun l => name (some l)) _ fun l => part (some l))).trans
      (rest (run.fits fits) name exit part)

/-- **A Turing machine carries out a program,** in the space that its stacks take. -/
theorem exists_machine (c : Program K) : ∃ M : TuringMachine, ∀ x h s, Runs x h c ⟨1, fun _ => [], []⟩ s →
    (∃ t, M.Outputs x s.output t) ∧ M.UsesSpace x h := by
  let S := machine (c.boxes id none) c.entry
  obtain ⟨M, outputs, space⟩ := S.exists_machine
  refine ⟨M, fun x h s run => ?_⟩
  obtain ⟨t, (halts : S.run x t = _), low⟩ :=
    run.stays (chart := c.boxes id none) (start := c.entry) ⟨by simp, by simp⟩ id none fun _ => rfl
  refine ⟨⟨2 * t, (outputs x _ t).2 (by rw [halts]; exact ⟨rfl, rfl⟩)⟩, space x h fun t' => ?_⟩
  obtain before | after := le_total t' t
  · exact low t' before
  have stopped : S.run x t' = S.run x t := by
    induction t', after using Nat.le_induction with
    | base => rfl
    | succ t' _ ih => rw [S.run_succ, ih, halts]; rfl
  exact stopped ▸ low t le_rfl

end Program

end MonotoneMatching
