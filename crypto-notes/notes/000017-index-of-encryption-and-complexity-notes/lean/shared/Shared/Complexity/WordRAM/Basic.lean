import Mathlib
import Shared.Complexity.Definitions.WordRAM

/-! # Runs of the word RAM -/

namespace Complexity.WordRAM

variable {w t t' : ℕ} {p : Program} {x r y y' : List ℕ}

/-- One step. A configuration that has halted stays as it is. -/
def Program.next (p : Program) (x : List ℕ) (c : Config w) : Config w :=
  match p[c.pc]? with
  | some i => i.exec x c
  | none => c

theorem Program.run_succ : p.run w x r (t + 1) = p.next x (p.run w x r t) := rfl

theorem Program.run_add (k : ℕ) : p.run w x r (t + k) = (p.next x)^[k] (p.run w x r t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem Program.run_eq_iterate : p.run w x r t = (p.next x)^[t] ⟨0, fun _ => 0, fun _ => 0, r, []⟩ :=
  (congrArg _ (Nat.zero_add t).symm).trans (Program.run_add t)

theorem Program.next_of_halted {c : Config w} (h : p.length ≤ c.pc) : p.next x c = c := by
  simp [Program.next, List.getElem?_eq_none h]

theorem Program.run_of_halted (h : p.length ≤ (p.run w x r t).pc) (le : t ≤ t') : p.run w x r t' = p.run w x r t := by
  induction t', le using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [run_succ, ih, next_of_halted h]

theorem Program.Outputs.mono (h : p.Outputs w x r y t) (le : t ≤ t') : p.Outputs w x r y t' := by
  rwa [Outputs, run_of_halted h.1 le]

theorem Program.Outputs.unique (h : p.Outputs w x r y t) (h' : p.Outputs w x r y' t') : y = y' :=
  (h.mono (le_max_left t t')).2.symm.trans (h'.mono (le_max_right t t')).2

/-- The instructions `l` stand in the program `p` from the position `pos` on. -/
def Placed (p : Program) : ℕ → List Instr → Prop
  | _, [] => True
  | pos, i :: l => p[pos]? = some i ∧ Placed p (pos + 1) l

theorem placed_append {pos : ℕ} {l l' : List Instr} :
    Placed p pos (l ++ l') ↔ Placed p pos l ∧ Placed p (pos + l.length) l' := by
  induction l generalizing pos with
  | nil => simp [Placed]
  | cons i l ih => simp [Placed, ih, and_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem placed_suffix (l l' : List Instr) : Placed (l ++ l') l.length l' := by
  induction l' generalizing l with
  | nil => trivial
  | cons i l' ih => exact ⟨by simp, by simpa using ih (l ++ [i])⟩

end Complexity.WordRAM
