/-!
# Turing machines

The deterministic multitape machine of the textbooks. It has a read-only input tape, finitely many work tapes that
are infinite in both directions, and a write-only output. This file uses only core Lean.
-/

namespace Complexity

/-- A movement of a head. -/
inductive Move
  | left | stay | right

/-- The change in the position of the head. -/
def Move.offset : Move → Int
  | .left => -1
  | .stay => 0
  | .right => 1

/-- What a machine does in one step. A cell of a tape holds a bit or is blank (`none`). -/
structure TuringMachine.Action (states tapes : Nat) where
  /-- The next state, or `none` to halt. -/
  next : Option (Fin states)
  /-- The movement of the input head. -/
  inputMove : Move
  /-- What is written under the head of each work tape. -/
  write : Fin tapes → Option Bool
  /-- The movement of each of these heads, after it has written. -/
  move : Fin tapes → Move
  /-- The bit that is appended to the output, if any. -/
  print : Option Bool

/-- A Turing machine. Its action depends on its state and on the cells under its heads. -/
structure TuringMachine where
  (states tapes : Nat)
  start : Fin states
  action : Fin states → Option Bool → (Fin tapes → Option Bool) → TuringMachine.Action states tapes

namespace TuringMachine

/-- A configuration. The state is `none` once the machine has halted. -/
structure Config (M : TuringMachine) where
  state : Option (Fin M.states)
  inputHead : Nat
  tape : Fin M.tapes → Int → Option Bool
  head : Fin M.tapes → Int
  output : List Bool

/-- The input tape holds `x` in the cells `1, …, x.length`, with a blank cell at each end. -/
def inputCell (x : List Bool) : Nat → Option Bool
  | 0 => none
  | i + 1 => x[i]?

/-- One step on the input `x`. The input head cannot move past the two blank cells. -/
def step (M : TuringMachine) (x : List Bool) (c : M.Config) : M.Config :=
  match c.state with
  | none => c
  | some q =>
    let a := M.action q (inputCell x c.inputHead) fun k => c.tape k (c.head k)
    { state := a.next
      inputHead := min (c.inputHead + a.inputMove.offset).toNat (x.length + 1)
      tape := fun k i => if i = c.head k then a.write k else c.tape k i
      head := fun k => c.head k + (a.move k).offset
      output := c.output ++ a.print.toList }

/-- The configuration after `t` steps on the input `x`. The work tapes start blank. -/
def run (M : TuringMachine) (x : List Bool) : Nat → M.Config
  | 0 => { state := some M.start, inputHead := 1, tape := fun _ _ => none, head := fun _ => 0, output := [] }
  | t + 1 => M.step x (M.run x t)

/-- On the input `x`, the machine halts within `t` steps, and its output is `y`. -/
def Outputs (M : TuringMachine) (x y : List Bool) (t : Nat) : Prop :=
  (M.run x t).state = none ∧ (M.run x t).output = y

/-- On the input `x`, no head of a work tape ever moves more than `s` cells from where it started. -/
def UsesSpace (M : TuringMachine) (x : List Bool) (s : Nat) : Prop :=
  ∀ t k, ((M.run x t).head k).natAbs ≤ s

end TuringMachine

end Complexity
