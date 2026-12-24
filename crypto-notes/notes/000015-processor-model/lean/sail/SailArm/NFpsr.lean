import SailArm.CDit
import Isa.A64.Forms.Other
/-! # msr of FPSR -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem fpsrWrite : AArch64_AutoGen_SysRegWrite l 3#2 3#3 4#4 1#3 4#4 t = FPSR_SysRegWrite_d0a803d1b7d0c76d l 3#2 3#3 4#4 1#3 4#4 t := by kernel_rfl
theorem fpsrWrite_spec (q : WP (FPSR_SysRegWrite_d0a803d1b7d0c76d l 3#2 3#3 4#4 1#3 4#4 t) σ Q F) : WP (AArch64_AutoGen_SysRegWrite l 3#2 3#3 4#4 1#3 4#4 t) σ Q F := .congr fpsrWrite q
theorem Regs.setFpsr' {v v' : W} (R : Regs reg σ) (e : v = v') : Regs (upd reg fpsrLoc v) (SailArm.set σ FPSR v') := by
  subst e; cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)
theorem msrFpsr (Rt : BitVec 5) (op2 : BitVec 3) (CRm CRn : BitVec 4) (op1 : BitVec 3) (o0 L : BitVec 1) (ok : (Rt == 31#5 && op2 == 1#3 && CRm == 4#4 && CRn == 4#4 && op1 == 3#3 && o0 == 1#1 && L == 0#1) = true) :
    Body (decode_msr_reg_aarch64_instrs_system_register_system Rt op2 CRm CRn op1 o0 L) [] (.msr .fpsr 31) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
  open_body
  simp [A64.sem, A64.rd] at h1
  subst h1
  obtain ⟨rfl, rfl, -⟩ := step_req h2
  open_does
  sail_run using [fpsrWrite_spec, pmuMask_spec, sysAccess_spec M] until [FPSR_SysRegWrite_d0a803d1b7d0c76d]
  have a := hc.fp1; have b := hc.fp2; have v := hc.vhe
  unfold inHost at a
  cases e1 : feat σ .FEAT_VHE <;> rcases bv1 (_get_HCR_EL2_Type_E2H (get σ HCR_EL2)) with e2 | e2 <;> rcases bv1 (_get_HCR_EL2_Type_TGE (get σ HCR_EL2)) with e3 | e3 <;> simp [e1, e2, e3] at a b v
  all_goals
    sail_run [hc.el, hc.fp3, a, b, e2, e3] until [writeReg]
    sail_run; post_plain
    exact (hr.set (by decide +kernel)).setFpsr' (by simp [ours, X, Mk_FPSR_Type])

end SailArm
