import SailX86.AluMac
/-! # add, or, adc, sbb, and, sub, xor, cmp between a register and a register or memory -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem aluRegRm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.toNat < 64 && h.op.toNat % 8 == 3 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI (aluMn (opcode_to_alu h.op.toNat)) [.r (reg4 h.r (regF bs h.k)) h.os, (h.rm bs h.k).op h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  generalize ho : opcode_to_alu op.toNat = o at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have o3 : Int.tmod op.toNat 8 = 3 := by rw [show Int.tmod op.toNat 8 = (op.toNat % 8 : Nat) from rfl, o2]; rfl
  rm_cases <;> cases w <;> cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, o3, ho] using [sc] until [fetch_modrm, fetch_modrm_raw]
    run_rm [hcmp, ho] using [alu_spec]
    alu_done
theorem aluRmReg (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.toNat < 64 && h.op.toNat % 8 == 1 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI (aluMn (opcode_to_alu h.op.toNat)) [(h.rm bs h.k).op h.os, .r (reg4 h.r (regF bs h.k)) h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  generalize ho : opcode_to_alu op.toNat = o at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have o3 : Int.tmod op.toNat 8 = 1 := by rw [show Int.tmod op.toNat 8 = (op.toNat % 8 : Nat) from rfl, o2]; rfl
  rm_cases <;> cases w <;> cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, o3, ho] using [sc] until [fetch_modrm, fetch_modrm_raw]
    run_rm [hcmp, ho] using [alu_spec]
    alu_done

end SailX86
