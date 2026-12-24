/-!
# The word RAM

A program is a finite list of instructions and does not depend on the word length `w`. It works on the registers that it
names and on a memory of `2 ^ w` words, all zero at the start. Every instruction takes one step. The input is a
read-only array, and the output is write-only. This file uses only core Lean.
-/

namespace Complexity.WordRAM

/-- The operations on two words. -/
inductive Op
  | add | sub | mul | div | mod | and | or | xor | shiftLeft | shiftRight | less

/-- Words are unsigned, and arithmetic is modulo `2 ^ w`. By convention `a / 0 = 0` and `a % 0 = a`. -/
def Op.eval {w : Nat} : Op → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b.toNat
  | .shiftRight, a, b => a >>> b.toNat
  | .less, a, b => if a < b then 1 else 0

/-- An instruction. Here `d`, `a` and `b` are names of registers. -/
inductive Instr
  /-- `d := c` -/
  | const (d c : Nat)
  /-- `d := a op b` -/
  | op (o : Op) (d a b : Nat)
  /-- `d := memory[a]` -/
  | load (d a : Nat)
  /-- `memory[a] := b` -/
  | store (a b : Nat)
  /-- `d := input[a]`, or 0 beyond the end of the input. -/
  | input (d a : Nat)
  /-- `d :=` the number of words of the input. -/
  | length (d : Nat)
  /-- `d :=` the next word of a stream, which holds the random words of a randomized program or the guesses of a
  nondeterministic one. -/
  | draw (d : Nat)
  /-- Append `a` to the output. -/
  | print (a : Nat)
  /-- Go to the instruction with the number `target` if `a = 0`. -/
  | jumpIfZero (a target : Nat)

/-- A program halts when it runs or jumps past its last instruction. -/
abbrev Program := List Instr

structure Config (w : Nat) where
  /-- The number of the next instruction. -/
  pc : Nat
  reg : Nat → BitVec w
  mem : BitVec w → BitVec w
  /-- The part of the stream that has not been drawn. An empty stream gives zeros. -/
  stream : List Nat
  output : List Nat

variable {w : Nat}

/-- Write `v` to the register `d` and go to the next instruction. -/
def Config.assign (c : Config w) (d : Nat) (v : BitVec w) : Config w :=
  { c with pc := c.pc + 1, reg := fun r => if r = d then v else c.reg r }

/-- The effect of an instruction, when the input is `x`. -/
def Instr.exec (x : List Nat) (c : Config w) : Instr → Config w
  | .const d v => c.assign d (.ofNat w v)
  | .op o d a b => c.assign d (o.eval (c.reg a) (c.reg b))
  | .load d a => c.assign d (c.mem (c.reg a))
  | .store a b => { c with pc := c.pc + 1, mem := fun i => if i = c.reg a then c.reg b else c.mem i }
  | .input d a => c.assign d (.ofNat w (x.getD (c.reg a).toNat 0))
  | .length d => c.assign d (.ofNat w x.length)
  | .draw d => { c.assign d (.ofNat w (c.stream.headD 0)) with stream := c.stream.tail }
  | .print a => { c with pc := c.pc + 1, output := c.output ++ [(c.reg a).toNat] }
  | .jumpIfZero a target => { c with pc := if c.reg a = 0 then target else c.pc + 1 }

/-- The configuration after `t` steps with words of `w` bits, the input `x` and the stream `r`. The numbers in `x` and
`r` are read modulo `2 ^ w`. A deterministic run has `r = []`. -/
def Program.run (p : Program) (w : Nat) (x r : List Nat) : Nat → Config w
  | 0 => { pc := 0, reg := fun _ => 0, mem := fun _ => 0, stream := r, output := [] }
  | t + 1 =>
    let c := p.run w x r t
    match p[c.pc]? with
    | some i => i.exec x c
    | none => c

/-- The program halts within `t` steps, and its output is `y`. A statement has to fix or bound `w`, since long words compute
too much in one step and a program can find out `w`. -/
def Program.Outputs (p : Program) (w : Nat) (x r y : List Nat) (t : Nat) : Prop :=
  p.length ≤ (p.run w x r t).pc ∧ (p.run w x r t).output = y

/-- The program keeps to the first `s` words of its memory: the others stay zero. So space is measured by the largest address
that ever holds a nonzero word, and the registers, the input and the output are not counted. -/
def Program.UsesSpace (p : Program) (w : Nat) (x r : List Nat) (s : Nat) : Prop :=
  ∀ t i, s ≤ i.toNat → (p.run w x r t).mem i = 0

end Complexity.WordRAM
