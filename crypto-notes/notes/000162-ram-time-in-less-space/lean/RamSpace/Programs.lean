import RamSpace.Programs.Packing
import RamSpace.Statements

/-!
# A textbook program is a word RAM

It is a script that starts with an empty memory. Its instructions for reading the input are assignments like any other.
-/

namespace RamSpace

open Complexity WordRAM

/-- Every draw gives the word `drawn`. -/
def textbookAction (format : InputFormat) (drawn : Formula) : Instr → Action
  | .const d c => .assign d { eval := fun {w} _ _ => .ofNat w c }
  | .op o d a b => .assign d { eval := fun _ reg => o.eval (reg a) (reg b) }
  | .input d a => .assign d { eval := fun {w} x reg => .ofNat w ((format.words w x).getD (reg a).toNat 0) }
  | .length d => .assign d { eval := fun {w} x _ => .ofNat w (format.words w x).length }
  | .draw d => .assign d drawn
  | .load d a => .load d a
  | .store a b => .store a b
  | .print a => .print a
  | .jumpIfZero a target => .jumpIfZero a target

def textbookScript (p : Program) (format : InputFormat) (drawn : Formula) : Script :=
  ⟨p.map (textbookAction format drawn), [], { eval := fun {w} _ _ => .ofNat w 0 }⟩

theorem run_textbookScript (p : Program) (format : InputFormat) {drawn : Formula} {w : ℕ} {x : List Bool} {r : List ℕ} (t : ℕ)
    (same : ∀ i < t, ∀ reg, .ofNat w (r[i]?.getD 0) = drawn.eval x reg) :
    let c := (textbookScript p format drawn).run w x t
    ∃ k ≤ t, p.run w (format.words w x) r t = ⟨c.pc, c.reg, c.mem, r.drop k, c.output.map BitVec.toNat⟩ := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨k, le, ih⟩ := ih fun i lt => same i (by omega)
    simp only [Program.run, Script.run, ih]
    generalize (textbookScript p format drawn).run w x t = c
    simp only [textbookScript, List.getElem?_map]
    rcases p[c.pc]? with _ | i
    · exact ⟨k, by omega, rfl⟩
    refine ⟨if let .draw _ := i then k + 1 else k, by split <;> omega, ?_⟩
    cases i <;> simp [textbookAction, Instr.exec, Action.exec, Config.assign, AnyOperations.Config.assign, funext_iff,
      Function.update_apply, same k (by omega) c.reg]

theorem outputs_iff (p : Program) (format : InputFormat) {drawn : Formula} {w t : ℕ} {x : List Bool} {r y : List ℕ}
    (same : ∀ i < t, ∀ reg, .ofNat w (r[i]?.getD 0) = drawn.eval x reg) :
    let s := textbookScript p format drawn
    p.Outputs w (format.words w x) r y t ↔ s.code.length ≤ (s.run w x t).pc ∧ (s.run w x t).output.map BitVec.toNat = y := by
  obtain ⟨k, -, run⟩ := run_textbookScript p format t same
  simp only [Program.Outputs, run, textbookScript, List.length_map]

/-- **A program is a special case of Definition 3.3.** -/
theorem programs_are_rams : ProgramsAreRAMs := by
  intro p format
  obtain ⟨c, ram⟩ := (textbookScript p format { eval := fun {w} _ _ => .ofNat w 0 }).exists_ram
  refine ⟨c, fun w K t ⟨length, decides⟩ => ?_⟩
  obtain ⟨R, longer, same⟩ := ram w length
  exact ⟨R, longer, fun x => same _ _ _ ((outputs_iff p format fun _ _ _ => rfl).1 (decides x))⟩

end RamSpace
