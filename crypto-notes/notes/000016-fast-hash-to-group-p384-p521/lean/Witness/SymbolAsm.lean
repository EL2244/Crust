import Proof.SymbolLanes

/-! The hypotheses of the theorems on the steps in assembly hold together, and registers that coincide break them. -/
namespace Symbol.Asm
open Isa Isa.Core Isa.X86

/-- One instruction at each address from 0 on. -/
def load (code : List Instr) : Env := ⟨fun a => code[a.toNat]?.map (·, a + 1), fun | .code i => .ofNat 64 i | _ => 0⟩

theorem x86_witness : Apart Name.ctorIdx x86Names 16 ∧ At (load (x86 Name.ctorIdx)) (x86 Name.ctorIdx) 0 16 :=
  ⟨by decide, by repeat first | exact rfl | refine ⟨_, rfl, ?_⟩⟩

theorem a64_witness : Apart Name.ctorIdx a64Names 31 ∧ At (load (a64 Name.ctorIdx)) (a64 Name.ctorIdx) 0 12 :=
  ⟨by decide, by repeat first | exact rfl | refine ⟨_, rfl, ?_⟩⟩

theorem lanes_witness : Apart Name.ctorIdx laneNames 16 ∧ At (load (lanes Name.ctorIdx)) (lanes Name.ctorIdx) 0 12 :=
  ⟨by decide, by repeat first | exact rfl | refine ⟨_, rfl, ?_⟩⟩

/-- With `zero` in the register of `t`, an even `g = 2` does not come out as 1. -/
theorem x86_shared :
    let ρ : Name → Nat := fun k => if k = .zero then 4 else k.ctorIdx
    ((run (load (x86 ρ)) 16 (fun _ _ => 0) ⟨fun l => if l = 0 ∨ l = 1 then 2 else 0, fun _ => 0, 0⟩).map
      (·.1.reg 1)) = some (-1) := by decide +kernel

/-- With `n` in the register of `a`, the sum `t` gets the new word. -/
theorem a64_shared :
    let ρ : Name → Nat := fun k => if k = .n then 0 else k.ctorIdx
    ((run (load (a64 ρ)) 12 (fun _ _ => 0) ⟨fun l => if l = A64.xLoc 1 then 3 else 0, fun _ => 0, 0⟩).map
      (·.1.reg (A64.xLoc 4))) = some 1 := by decide +kernel

/-- With `ones` at 0, the counter stands still. -/
theorem lanes_constant :
    ((run (load (lanes Name.ctorIdx)) 12 (fun _ _ => 0) ⟨fun l => if l = Loc.v 12 0 then 1 else 0, fun _ => 0, 0⟩).map
      (·.1.reg (.v 2 0))) = some 0 := by decide +kernel

/-- What the theorems leave alone, by number: all but the registers written and the flags 16 to 19. -/
theorem x86_keeps (s : State) (h : s.rip = 0) (z : s.reg 9 = 0) :
    Runs (load (x86 Name.ctorIdx)) (x86 Name.ctorIdx) s 16 fun reg =>
      (∀ l < Loc.count, l ∉ [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18, 19] → reg l = s.reg l) ∧
      (⟨reg 0, reg 1, reg 2, reg 3, reg 4⟩ : Regs) = step ⟨s.reg 0, s.reg 1, s.reg 2, s.reg 3, s.reg 4⟩ := fun u =>
  let ⟨s', e, a, b, c, d, f⟩ := x86_step x86_witness.1 (h ▸ x86_witness.2) z u
  ⟨s', e, a, b, c, ⟨fun l _ hl => d.2 l hl, d.1⟩, f⟩

theorem a64_keeps (s : State) (h : s.rip = 0) :
    Runs (load (a64 Name.ctorIdx)) (a64 Name.ctorIdx) s 12 fun reg =>
      (∀ l < Loc.count, l ∉ [47, 55, 63, 71, 87, 95, 119, 127, 16, 17, 18, 19] → reg l = s.reg l) ∧
      (⟨reg 119, reg 47, reg 55, reg 63, reg 71⟩ : Regs) = step ⟨s.reg 39, s.reg 47, s.reg 55, s.reg 63, s.reg 71⟩ := fun u =>
  let ⟨s', e, a, b, c, d, f⟩ := a64_step a64_witness.1 (h ▸ a64_witness.2) u
  ⟨s', e, a, b, c, ⟨fun l hc hl => d.2 l (by revert l; decide +kernel), d.1⟩, f⟩

/-- Vector register n has the places from 32 + 8 n on. -/
theorem lanes_keeps (s : State) (h : s.rip = 0)
    (k : ∀ j < 2, s.reg (104 + j) = 0 ∧ s.reg (128 + j) = 1 ∧ s.reg (136 + j) = -1) :
    Runs (load (lanes Name.ctorIdx)) (lanes Name.ctorIdx) s 12 fun reg =>
      (∀ l < Loc.count, l < 40 ∨ 80 ≤ l ∧ l < 96 ∨ 104 ≤ l ∧ l < 112 ∨ 120 ≤ l → reg l = s.reg l) ∧
      ∀ j < 2, (⟨reg (112 + j), reg (40 + j), reg (48 + j), reg (56 + j), reg (64 + j)⟩ : Regs) =
        step ⟨s.reg (32 + j), s.reg (40 + j), s.reg (48 + j), s.reg (56 + j), s.reg (64 + j)⟩ := fun u =>
  let ⟨s', e, a, b, c, d, f⟩ := lanes_step lanes_witness.1 (h ▸ lanes_witness.2) k u
  ⟨s', e, a, b, c, ⟨fun l hc hl => d.2 l (by revert l; decide +kernel), d.1⟩, f⟩

section
variable {Q : (Loc → W) → Prop}
def start : State := ⟨fun l => if l = Loc.cf ∨ l = 1 then 1 else 0, fun _ => 0, 0⟩
def seen (code : List Instr) : Option (List Event × Byte × W) :=
  (run (load code) code.length (fun _ _ => 0) start).map fun r => (r.2, r.1.mem 0, r.1.rip)

theorem Runs.seen {code b} (h : Runs (load code) code start b Q) :
    seen code = some ((places (load code) code.length 0).map (⟨·, 0, 0, false, []⟩), 0, b) := by
  obtain ⟨s', e, a, r, m, -, f⟩ := h fun _ _ => 0
  simp only [Asm.seen, a, Option.map_some, m, r, f]; rfl

/-- A load, a store, and jumps that reach the same end in another order are refused. -/
theorem not_load : ¬Runs (load [{ mn := .s .xor, ops := [.r 1 64, .mem { base := some 0 }] }])
    [{ mn := .s .xor, ops := [.r 1 64, .mem { base := some 0 }] }] start 1 Q :=
  fun h => absurd h.seen (by decide +kernel)
theorem not_store : ¬Runs (load [{ mn := .s .mov, ops := [.mem { base := some 0, size := 8 }, .r 1 64] }])
    [{ mn := .s .mov, ops := [.mem { base := some 0, size := 8 }, .r 1 64] }] start 1 Q :=
  fun h => absurd h.seen (by decide +kernel)
def jumps : List Instr := [2, 3, 1].map (fun i => { mn := .s (.jcc .b), ops := [.label (.code i)] }) ++ [{ mn := .s .nop }]
theorem not_jumps : ¬Runs (load jumps) jumps start 4 Q ∧ (seen jumps).map (·.2.2) = some 4 :=
  ⟨fun h => absurd h.seen (by decide +kernel), by decide +kernel⟩
end

end Symbol.Asm
