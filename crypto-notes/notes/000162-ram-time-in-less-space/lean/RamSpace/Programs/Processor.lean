import RamSpace.Programs.Scripts

/-!
# A script, apart from its memory

What a script holds outside its memory is a constant number of words. In each step this processor reads one cell and
writes one cell, as Definition 3.1 demands. When it has nothing to write, it repeats its last write.
-/

namespace RamSpace

open AnyOperations (Config)

structure Processor (w : ℕ) where
  pc : ℕ
  reg : ℕ → Word w
  /-- The address of the last write. -/
  address : Word w
  /-- The word that was written there. -/
  data : Word w
  /-- Whether the last word printed was 1. -/
  accepts : Bool

/-- The register that an action changes, or the place to which it jumps. -/
def Action.destination : Action → ℕ
  | assign d _ | load d _ | jumpIfZero _ d => d
  | store .. | print _ => 0

/-- `N` exceeds all values of the program counter and the names of all registers that are ever different from zero. -/
structure NamesBelow (p : Script) (N : ℕ) : Prop where
  two_le : 2 ≤ N
  length : p.code.length < N
  registers : p.registers.length ≤ N
  destination : ∀ i ∈ p.code, i.destination < N

theorem exists_namesBelow (p : Script) : ∃ N, NamesBelow p N :=
  ⟨(p.code.map Action.destination).sum + p.code.length + p.registers.length + 2, by omega, by omega, by omega, fun i mem => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Action.destination) mem)
    omega⟩

namespace Processor

variable {w N : ℕ} {p : Script} {x : List Bool}

/-- Before its first write, the processor writes to the cell 0 what is there already. -/
def start (c : Config w) : Processor w := ⟨0, c.reg, 0, c.mem 0, false⟩

/-- The address that is read for an action. -/
def source (s : Processor w) : Option Action → Word w
  | some (.load _ a) => s.reg a
  | _ => s.address

def assign (s : Processor w) (d : ℕ) (v : Word w) : Processor w :=
  { s with pc := s.pc + 1, reg := Function.update s.reg d v }

/-- The effect of the current action, if there is one, when the input is `x` and the word `v` has been read. -/
def exec (s : Processor w) (x : List Bool) (v : Word w) : Option Action → Processor w
  | some (.assign d f) => s.assign d (f.eval x s.reg)
  | some (.load d _) => s.assign d v
  | some (.store a b) => { s with pc := s.pc + 1, address := s.reg a, data := s.reg b }
  | some (.print a) => { s with pc := s.pc + 1, accepts := (s.reg a).toNat = 1 }
  | some (.jumpIfZero a target) => { s with pc := if s.reg a = .ofNat w 0 then target else s.pc + 1 }
  | none => s

/-- The processor after `t` steps of the script. -/
def run (p : Script) (w : ℕ) (x : List Bool) : (t : ℕ) → Processor w
  | 0 => start (p.start w x)
  | t + 1 => let s := run p w x t; s.exec x ((p.run w x t).mem (s.source p.code[s.pc]?)) p.code[s.pc]?

/-- `s` is the processor of the configuration `c`. -/
structure Tracks (s : Processor w) (c : Config w) : Prop where
  pc : s.pc = c.pc
  reg : s.reg = c.reg
  written : c.mem s.address = s.data
  accepts : s.accepts = decide ((c.output.map BitVec.toNat).getLast? = some 1)

theorem tracks_run (p : Script) (w : ℕ) (x : List Bool) (t : ℕ) : (run p w x t).Tracks (p.run w x t) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨pc, reg, written, accepts⟩ := ih
    simp only [run, Script.run, pc]
    rcases p.code[(p.run w x t).pc]? with _ | ⟨⟨⟩⟩ <;> constructor <;>
      simp [exec, assign, source, Action.exec, Config.assign, *]

/-- A step changes the memory by the write that the processor then holds. -/
theorem mem_succ (t : ℕ) (α : Word w) : (p.run w x (t + 1)).mem α =
    if α = (run p w x (t + 1)).address then (run p w x (t + 1)).data else (p.run w x t).mem α := by
  obtain ⟨pc, reg, written, -⟩ := tracks_run p w x t
  have again : (p.run w x t).mem α = if α = (run p w x t).address then (run p w x t).data else (p.run w x t).mem α := by
    split <;> simp [*]
  simp only [run, Script.run, pc]
  rcases p.code[(p.run w x t).pc]? with _ | i
  · exact again
  cases i with
  | store => simp only [exec, Option.elim, Action.exec, reg, Function.update_apply]
  | _ => exact again

/-- The program counter is below `N`, and only the first `N` registers are in use. -/
def Below (s : Processor w) (N : ℕ) : Prop := s.pc < N ∧ ∀ r, N ≤ r → s.reg r = 0

theorem below_run (h : NamesBelow p N) (t : ℕ) : (run p w x t).Below N := by
  induction t with
  | zero =>
    refine ⟨Nat.zero_lt_of_lt h.length, fun r le => ?_⟩
    simp only [run, start, Script.start, List.getElem?_eq_none (h.registers.trans le), Option.elim]
  | succ t ih =>
    rw [run]
    rcases eq : p.code[(run p w x t).pc]? with _ | i
    · exact ih
    have next : (run p w x t).pc + 1 < N := Nat.lt_of_le_of_lt (List.getElem?_eq_some_iff.1 eq).1 h.length
    have named := h.destination i (List.mem_of_getElem? eq)
    cases i with
    | store | print => exact ⟨next, ih.2⟩
    | jumpIfZero => exact ⟨by simp only [exec]; split <;> assumption, ih.2⟩
    | _ => exact ⟨next, fun r le => (Function.update_of_ne (named.trans_le le).ne' _ _).trans (ih.2 r le)⟩

end Processor

end RamSpace
