import RamSpace.Definitions

/-!
# The word RAM of the introduction

A fixed program works on the registers that it names and on a memory of `w`-bit words. In one step it may apply any operation
that is computable in space `O(w)`. The input lies in the first cells of the memory, as at the end of Section 3.
-/

namespace RamSpace.AnyOperations

open Complexity Filter Shared

/-- An operation on `k` words. One Turing machine computes it for all word lengths `w`, in space `O(w)`. A constant is an
operation on no words. -/
structure Operation (k : ℕ) where
  eval {w : ℕ} : (Fin k → Word w) → Word w
  small : ∃ (T : TuringMachine) (c : ℕ), ∀ (w : ℕ) (u : Fin k → Word w),
    OutputsInSpace T (unary w ++ (List.ofFn u).flatMap wordBits) (wordBits (eval u)) (c * w + c)

/-- Here `d`, `a` and `b` are names of registers. -/
inductive Instruction
  /-- `d := o(a₁, …, aₖ)` -/
  | apply {k : ℕ} (o : Operation k) (d : ℕ) (a : Fin k → ℕ)
  /-- `d := memory[a]` -/
  | load (d a : ℕ)
  /-- `memory[a] := b` -/
  | store (a b : ℕ)
  /-- Append `a` to the output. -/
  | print (a : ℕ)
  /-- Go to the instruction with the number `target` if `a = 0`. -/
  | jumpIfZero (a target : ℕ)

structure Config (w : ℕ) where
  /-- The number of the next instruction. -/
  pc : ℕ
  reg : ℕ → Word w
  mem : Word w → Word w
  output : List (Word w)

/-- Write `v` to the register `d` and go to the next instruction. -/
def Config.assign {w : ℕ} (c : Config w) (d : ℕ) (v : Word w) : Config w :=
  { c with pc := c.pc + 1, reg := Function.update c.reg d v }

def Instruction.exec {w : ℕ} (c : Config w) : Instruction → Config w
  | apply o d a => c.assign d (o.eval fun i => c.reg (a i))
  | load d a => c.assign d (c.mem (c.reg a))
  | store a b => { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg b) }
  | print a => { c with pc := c.pc + 1, output := c.output ++ [c.reg a] }
  | jumpIfZero a target => { c with pc := if c.reg a = 0 then target else c.pc + 1 }

/-- At the start the memory holds the input `x`, with `b` bits in each cell, and then zeros. The registers 0 and 1 hold the low
and the high word of the length of `x`, which may be as large as `2 ^ w`. -/
def Config.start (w b : ℕ) (x : List Bool) : Config w where
  pc := 0
  reg r := .ofNat w ([x.length, x.length / 2 ^ w].getD r 0)
  mem α := .ofNat w (Nat.ofBits fun j : Fin b => x.getD (α.toNat * b + j) false)
  output := []

/-- A program, with a word length `w(n) ≥ log n`. -/
structure Computer where
  program : List Instruction
  w : ℕ → ℕ
  one_le : ∀ n, 1 ≤ w n
  le_two_pow : ∀ n, n ≤ 2 ^ w n
  /-- Whether a cell holds `w` bits of the input or just one. -/
  packed : Bool

namespace Computer

/-- The configuration after `t` steps on the input `x`. The program halts when it runs or jumps past its last instruction. -/
def run (C : Computer) (x : List Bool) : (t : ℕ) → Config (C.w x.length)
  | 0 => .start _ (if C.packed then C.w x.length else 1) x
  | t + 1 =>
    let c := C.run x t
    match C.program[c.pc]? with
    | some i => i.exec c
    | none => c

/-- On the input `x`, the program halts within `t` steps, and it has printed the words `y`. -/
def Outputs (C : Computer) (x : List Bool) (y : List (Word (C.w x.length))) (t : ℕ) : Prop :=
  C.program.length ≤ (C.run x t).pc ∧ (C.run x t).output = y

open Classical in
def Decides (C : Computer) (K : Lang) (t : ℕ → ℕ) : Prop := ∀ x, C.Outputs x [if x ∈ K then 1 else 0] (t x.length)

end Computer

/-! ## What is proved -/

/-- This machine is a special case of Definition 3.3, with the same time and with words that are longer by a constant factor. -/
def IsRAM : Prop :=
  ∀ C : Computer, ∃ (R : RAM) (c : ℕ), (∀ n, R.w n = c * C.w n) ∧ ∀ K t, C.Decides K t → R.Decides K t

/-- **Theorem 1.1** for this machine. -/
def Simulation : Prop :=
  ∀ (C : Computer) (K : Lang) (t : ℕ → ℕ), SpaceConstructible C.w → C.Decides K t →
    K ∈ DSPACE fun n => spaceBound (t n) (C.w n)

/-- **Theorem 1.2** for this machine. -/
def LowerBound : Prop :=
  ∃ K ∈ DSPACE fun n => n, ∀ (C : Computer) (t : ℕ → ℕ) (ε : ℝ), 0 < ε → ExponentAtMost C.w 0 →
    (fun n => (t n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (3 / 2 - ε)) → ¬ C.Decides K t

/-- If the word length is space constructible, then whatever a program prints in `t` steps, a Turing machine prints in space
`O(t^(2/3) · w · log(tw))`, even if the output is longer than that. So a function that a program computes in `t` steps, however
its addresses depend on its data, cannot force someone with unlimited time to use more than `O(t^(2/3) · log(tw))` words. This is what the
introduction says of explicit memory-hard functions. -/
def FunctionSimulation : Prop :=
  ∀ C : Computer, SpaceConstructible C.w → ∃ (T : TuringMachine) (c : ℕ), ∀ x y t, 1 ≤ t → C.Outputs x y t →
    OutputsInSpace T x (y.flatMap wordBits) (c * spaceBound t (C.w x.length) + c)

end RamSpace.AnyOperations
