import RamSpace.AnyOperations.Statement
import RamSpace.Background.Strings

/-!
# A common form for programs

The two kinds of program differ in their operations and in where they find their input. A *script* covers both: its
assignments, its first registers and its first memory are given by any formulas that take space `O(w)` and may read the input.
-/

namespace RamSpace

open AnyOperations (Config)

/-- A word that is computed from the input and the registers in space `O(w)`. -/
structure Formula where
  eval {w : ℕ} (x : List Bool) (reg : ℕ → Word w) : Word w
  computes : ∀ ⦃α : Type⦄ ⦃Γ : Context α⦄ ⦃w : α → ℕ⦄ ⦃x : α → List Bool⦄ ⦃reg : ∀ a, ℕ → Word (w a)⦄, Γ.Computes w → Γ.Fits w →
    Γ.Reads x → (∀ r, Γ.Computes fun a => reg a r) → Γ.Computes fun a => eval (x a) (reg a) := by intros; space

inductive Action
  | assign (d : ℕ) (f : Formula)
  | load (d a : ℕ)
  | store (a b : ℕ)
  | print (a : ℕ)
  | jumpIfZero (a target : ℕ)

variable {w t t' : ℕ} {x : List Bool}

def Action.exec (x : List Bool) (c : Config w) : Action → Config w
  | assign d f => c.assign d (f.eval x c.reg)
  | load d a => c.assign d (c.mem (c.reg a))
  | store a b => { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg b) }
  | print a => { c with pc := c.pc + 1, output := c.output ++ [c.reg a] }
  | jumpIfZero a target => { c with pc := if c.reg a = 0 then target else c.pc + 1 }

/-- The bits that the current action prints. -/
def Action.printed (reg : ℕ → Word w) : Option Action → List Bool
  | some (print a) => wordBits (reg a)
  | _ => []

structure Script where
  code : List Action
  /-- The first values of the first few registers. The others start at zero. -/
  registers : List Formula
  /-- The first content of a cell, when the registers hold its address. -/
  memory : Formula

namespace Script

def start (p : Script) (w : ℕ) (x : List Bool) : Config w :=
  ⟨0, fun r => p.registers[r]?.elim 0 (·.eval x fun _ => 0), fun α => p.memory.eval x fun _ => α, []⟩

def run (p : Script) (w : ℕ) (x : List Bool) : (t : ℕ) → Config w
  | 0 => p.start w x
  | t + 1 => let c := p.run w x t; p.code[c.pc]?.elim c (·.exec x c)

/-- The script halts within `t` steps, and it has printed the bit `b` as a word. -/
def Answers (p : Script) (w : ℕ) (x : List Bool) (b : Bool) (t : ℕ) : Prop :=
  p.code.length ≤ (p.run w x t).pc ∧ (p.run w x t).output.map BitVec.toNat = [b.toNat]

variable {p : Script}

/-- A script that has halted did so at a first moment, and nothing has changed since. -/
theorem exists_first_halt (halted : p.code.length ≤ (p.run w x t).pc) :
    ∃ first ≤ t, p.run w x first = p.run w x t ∧ ∀ i < first, (p.run w x i).pc < p.code.length := by
  have halts : ∃ i, p.code.length ≤ (p.run w x i).pc := ⟨t, halted⟩
  have rests (u) (le : Nat.find halts ≤ u) : p.run w x u = p.run w x (Nat.find halts) := by
    induction u, le using Nat.le_induction with
    | base => rfl
    | succ u _ ih => simp only [run, ih, List.getElem?_eq_none (Nat.find_spec halts), Option.elim]
  have early : Nat.find halts ≤ t := Nat.find_min' _ halted
  exact ⟨_, early, (rests t early).symm, fun i lt => Nat.lt_of_not_le (Nat.find_min halts lt)⟩

/-- The output consists of what the single steps print. -/
theorem output_eq (p : Script) (w : ℕ) (x : List Bool) (t : ℕ) : (p.run w x t).output.flatMap wordBits =
    (List.range t).flatMap fun i => Action.printed (p.run w x i).reg p.code[(p.run w x i).pc]? := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton, run]
    rcases p.code[(p.run w x t).pc]? with _ | ⟨⟨⟩⟩ <;> simp [Action.exec, Action.printed, Config.assign]

end Script

end RamSpace
