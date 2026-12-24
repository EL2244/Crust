import SailX86.AluMac
/-! # The eight operations with a constant -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem aluImm8 (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x83#8 && bs.length == (h.rm bs h.k).fin + 1) = true) :
    Executes bs [] (sI (aluMn (group1_op (regF bs h.k).toNat)) [(h.rm bs h.k).op h.os, immOf h.os ((bs.getD (h.rm bs h.k).fin 0#8).signExtend 64)]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  generalize ho : group1_op ((bs.getD k 0#8).extractLsb' 3 3).toNat = o at *
  open_exec
  have sc := (scan_spec H hs code p).1
  rm_cases <;> cases w <;> cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, ho] using [sc] until [fetch_modrm, fetch_modrm_raw]
    run_rm [hcmp, ho] using [alu_spec]
    alu_done
theorem aluImm32 (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x81#8 && bs.length == (h.rm bs h.k).fin + 4) = true) :
    Executes bs [] (sI (aluMn (group1_op (regF bs h.k).toNat)) [(h.rm bs h.k).op h.os, immOf h.os ((imm bs (h.rm bs h.k).fin 4).signExtend 64)]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  generalize ho : group1_op ((bs.getD k 0#8).extractLsb' 3 3).toNat = o at *
  open_exec
  have sc := (scan_spec H hs code p).1
  rm_cases <;> cases w <;> cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, ho] using [sc] until [fetch_modrm, fetch_modrm_raw]
    run_rm [hcmp, ho] using [alu_spec]
    alu_done
theorem aluAcc (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.toNat < 64 && h.op.toNat % 8 == 5 && bs.length == h.k + 4) = true) :
    Executes bs [] (sI (aluMn (opcode_to_alu h.op.toNat)) [.r 0 h.os, immOf h.os ((imm bs h.k 4).signExtend 64)]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize ho : opcode_to_alu op.toNat = o at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have o3 : Int.tmod op.toNat 8 = 5 := by rw [show Int.tmod op.toNat 8 = (op.toNat % 8 : Nat) from rfl, o2]; rfl
  cases w <;> cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, o3, ho, hcmp, p] using [sc, alu_spec]
    alu_done

end SailX86
