import RamSpace.AnyOperations.Operations
import RamSpace.LowerBound
import RamSpace.Programs.Output

/-!
# The theorems for the word RAM of the introduction

Its program is a script, and so a word RAM in the sense of Definition 3.3.
-/

namespace RamSpace.AnyOperations

open Complexity Context

/-! ## A program as a script -/

def Instruction.action : Instruction → Action
  | apply o d a => .assign d ⟨fun _ reg => o.eval fun i => reg (a i), fun _ _ _ _ _ hw fits _ h => o.computes hw fits fun _ => h _⟩
  | load d a => .load d a
  | store a b => .store a b
  | print a => .print a
  | jumpIfZero a target => .jumpIfZero a target

def Computer.script (C : Computer) : Script where
  code := C.program.map Instruction.action
  registers := [{ eval := fun {w} x _ => .ofNat w x.length }, { eval := fun {w} x _ => .ofNat w (x.length / 2 ^ w) }]
  memory :=
    { eval := fun {w} x reg => let b := if C.packed then w else 1; .ofNat w (readNumber b (x.drop ((reg 0).toNat * b)))
      computes := by intros; cases C.packed <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> space }

theorem Computer.run_script (C : Computer) (x : List Bool) (t : ℕ) : C.script.run (C.w x.length) x t = C.run x t := by
  induction t with
  | zero =>
    refine congrArg₂ (Config.mk 0 · · []) (funext fun | 0 | 1 | _ + 2 => rfl) (funext fun α => congrArg (BitVec.ofNat _) ?_)
    simp only [readNumber, List.getElem?_drop, List.getD_eq_getElem?_getD]
  | succ t ih =>
    rw [Script.run, run, ih]
    simp only [script, List.getElem?_map]
    rcases C.program[(C.run x t).pc]? with _ | ⟨⟨⟩⟩ <;> rfl

theorem Computer.Outputs.script {C : Computer} {x y t} (h : C.Outputs x y t) :
    C.script.code.length ≤ (C.script.run (C.w x.length) x t).pc ∧ (C.script.run (C.w x.length) x t).output = y := by
  rwa [run_script, Computer.script, List.length_map]

/-! ## The theorems -/

theorem is_ram : IsRAM := by
  intro C
  obtain ⟨c, ram⟩ := C.script.exists_ram
  obtain ⟨R, longer, same⟩ := ram C.w fun n => ⟨C.one_le n, C.le_two_pow n⟩
  refine ⟨R, c, longer, fun K t decides x => ?_⟩
  obtain ⟨halted, output⟩ := (decides x).script
  refine same _ _ _ ⟨halted, ?_⟩
  have : 1 % 2 ^ C.w x.length = 1 := Nat.one_mod_two_pow (C.one_le _)
  by_cases mem : x ∈ K <;> simp [output, mem, this]

theorem simulation : Simulation := by
  intro C K t constructible decides
  obtain ⟨R, c, longer, same⟩ := is_ram C
  exact R.simulation_of_longer longer C.le_two_pow constructible (same K t decides)

theorem lower_bound : LowerBound := by
  obtain ⟨K, linear, hard⟩ := RamSpace.lower_bound
  refine ⟨K, linear, fun C t ε hε short fast decides => ?_⟩
  obtain ⟨R, c, longer, same⟩ := is_ram C
  exact hard R t ε hε (funext longer ▸ short.const_mul c) fast (same K t decides)

theorem function_simulation : FunctionSimulation := by
  intro C constructible
  obtain ⟨T, c, prints⟩ := C.script.exists_printer C.one_le C.le_two_pow constructible
  exact ⟨T, c, fun x y t pos outputs => outputs.script.2 ▸ prints x t pos outputs.script.1⟩

end RamSpace.AnyOperations
