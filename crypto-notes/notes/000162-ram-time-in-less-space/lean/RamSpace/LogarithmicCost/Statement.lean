import RamSpace.Definitions

/-!
# RAMs with logarithmic cost

This is the second model of Section 7.3, after Cook and Reckhow. The cells `X[i]` hold integers of any length, which can be added
and subtracted and used as addresses. An instruction is charged for the lengths of the numbers that it looks at.
-/

namespace RamSpace.LogarithmicCost

open Complexity Filter

inductive Instruction
  /-- `X[d] := z` -/
  | const (d z : ℤ)
  /-- `X[d] := X[i] + X[j]` -/
  | add (d i j : ℤ)
  /-- `X[d] := X[i] - X[j]` -/
  | sub (d i j : ℤ)
  /-- `X[d] := X[X[i]]` -/
  | load (d i : ℤ)
  /-- `X[X[i]] := X[j]` -/
  | store (i j : ℤ)
  /-- `X[d] :=` the next symbol of the input, as 1 or 2, or 0 after its end. -/
  | read (d : ℤ)
  /-- Go to the instruction with the number `target` if `X[i] > 0`. -/
  | jumpIfPositive (i : ℤ) (target : ℕ)

/-- The time of an instruction, when the memory is `X`. Here `Nat.size` is the number of binary digits. -/
def Instruction.cost (X : ℤ → ℤ) : Instruction → ℕ
  | const .. | read _ => 1
  | add _ i j | sub _ i j | store i j => 1 + (X i).natAbs.size + (X j).natAbs.size
  | load _ i => 1 + (X i).natAbs.size + (X (X i)).natAbs.size
  | jumpIfPositive i _ => 1 + (X i).natAbs.size

structure Config where
  /-- The number of the next instruction. -/
  pc : ℕ
  X : ℤ → ℤ
  /-- The number of symbols that have been read. -/
  position : ℕ
  /-- The total cost so far. -/
  time : ℕ

/-- Write `z` to the cell `d` and go to the next instruction. -/
def Config.assign (c : Config) (d z : ℤ) : Config := { c with pc := c.pc + 1, X := Function.update c.X d z }

/-- The effect of an instruction, when the input is `x`. -/
def Instruction.exec (x : List Bool) (c : Config) : Instruction → Config
  | const d z => c.assign d z
  | add d i j => c.assign d (c.X i + c.X j)
  | sub d i j => c.assign d (c.X i - c.X j)
  | load d i => c.assign d (c.X (c.X i))
  | store i j => c.assign (c.X i) (c.X j)
  | read d => { c.assign d (x[c.position]?.elim 0 fun b => b.toNat + 1) with position := c.position + 1 }
  | jumpIfPositive i target => { c with pc := if 0 < c.X i then target else c.pc + 1 }

/-- A program halts when it runs or jumps past its last instruction. -/
def step (p : List Instruction) (x : List Bool) (c : Config) : Config :=
  match p[c.pc]? with
  | some i => { i.exec x c with time := c.time + i.cost c.X }
  | none => c

def start : Config := { pc := 0, X := 0, position := 0, time := 0 }

/-- The program halts at a cost of at most `t(n)`, and `X[0]` is then positive just if its input is in `K`. -/
def Decides (p : List Instruction) (K : Lang) (t : ℕ → ℕ) : Prop :=
  ∀ x, ∃ steps : ℕ,
    let c := (step p x)^[steps] start
    p.length ≤ c.pc ∧ c.time ≤ t x.length ∧ (0 < c.X 0 ↔ x ∈ K)

/-- **Theorem 7.1.** Time `t ≥ n` on a RAM with logarithmic cost fits in space `O(t^(2/3) · log² t)`. -/
def Simulation : Prop :=
  ∀ (p : List Instruction) (K : Lang) (t : ℕ → ℕ), (∀ n, n ≤ t n) → Decides p K t →
    K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊

/-- **Its corollary.** Some language in linear space is not decided in time `O(n^(3/2 - ε))`, for any `ε > 0`, by any RAM with
logarithmic cost. -/
def LowerBound : Prop :=
  ∃ K ∈ DSPACE fun n => n, ∀ (p : List Instruction) (t : ℕ → ℕ) (ε : ℝ), 0 < ε →
    (fun n => (t n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (3 / 2 - ε)) → ¬ Decides p K t

end RamSpace.LogarithmicCost
