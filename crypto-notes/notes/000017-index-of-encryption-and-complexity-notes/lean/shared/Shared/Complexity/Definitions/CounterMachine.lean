/-!
# Counter machines

Minsky's machines, with finitely many states and counters that hold natural numbers. This file uses only core Lean.
-/

namespace Complexity

/-- What a machine with the counters `C` and the states `Q` does in one state. -/
inductive CounterMachine.Instr (C Q : Type)
  /-- Add 1 to the counter `i` and go to `next`. -/
  | inc (i : C) (next : Q)
  /-- If the counter `i` is positive, subtract 1 and go to `next`. Otherwise go to `ifZero`. -/
  | dec (i : C) (next ifZero : Q)

/-- The state and the counters after the instruction. Subtraction stops at zero. -/
def CounterMachine.Instr.exec {C Q : Type} [DecidableEq C] (c : C → Nat) : Instr C Q → Q × (C → Nat)
  | .inc i next => (next, fun j => if j = i then c j + 1 else c j)
  | .dec i next ifZero => (if c i = 0 then ifZero else next, fun j => if j = i then c j - 1 else c j)

/-- A machine with `k` counters. Besides the states `Fin states` it has a halting state, which is written `none`
and in which it does not start. -/
structure CounterMachine (k : Nat) where
  states : Nat
  start : Fin states
  instr : Fin states → CounterMachine.Instr (Fin k) (Option (Fin states))

namespace CounterMachine

variable {k : Nat}

/-- A state and the contents of the counters. -/
abbrev Config (M : CounterMachine k) : Type := Option (Fin M.states) × (Fin k → Nat)

/-- One step. Nothing happens in the halting state. -/
def step (M : CounterMachine k) : M.Config → M.Config
  | (none, c) => (none, c)
  | (some q, c) => (M.instr q).exec c

/-- The configuration after `t` steps. At the start, the counter 0 holds the input `n` and the others hold zero. -/
def run (M : CounterMachine k) (n : Nat) : Nat → M.Config
  | 0 => (some M.start, fun i => if i.val = 0 then n else 0)
  | t + 1 => M.step (M.run n t)

/-- On the input `n`, the machine halts with the counters `c`. -/
def HaltsWith (M : CounterMachine k) (n : Nat) (c : Fin k → Nat) : Prop := ∃ t, M.run n t = (none, c)

/-- The machine halts on the input `n`. -/
def Halts (M : CounterMachine k) (n : Nat) : Prop := ∃ c, M.HaltsWith n c

end CounterMachine

end Complexity
