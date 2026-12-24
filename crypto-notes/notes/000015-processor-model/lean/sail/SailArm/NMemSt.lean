import SailArm.MemRV
import SailArm.MemS
import SailArm.LanesBase
/-! # str of a vector register at a register offset; st2 -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem xVstReg (t n m : BitVec 5) (x : BitVec 3) (k b : Nat) (hb : b = 4 ∨ b = 8 ∨ b = 16) (tc : Bool) :
    Body (execute_aarch64_instrs_memory_single_simdfp_register (8 * b) (mrTy x) m.toNat .MemOp_STORE n.toNat false false k t.toNat tc false) []
      (.vstr b t.toNat (.idx (orSp n) m.toNat (mrExt x) k)) none := by
  open_body
  rcases hb with rfl | rfl | rfl <;> mr_open
  all_goals
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
    rw [eval_add] at ha
    open_does
    rw [mrEval hr _ _ (by omega)] at ha
    have c : Can T (·.w) _ _ := A
    try (have al : (get σ SP_EL0).toNat % 16 = 0 := by rw [← hr.sp]; exact sp_aligned (rq _ (.head _)))
    ours_simp [hr.sp, hr.x] at ha
    ours_simp [hr.lane]
    sail_run! [hc.el, hc.sample, hn, ← ha] using [mrExtend x] <;> post_store <;> regs_split
theorem vstReg (Rt Rn : BitVec 5) (S : BitVec 1) (x : BitVec 3) (Rm : BitVec 5) (opc size : BitVec 2)
    (ok : (x.getLsbD 1 && (opc == 2#2 && size == 0#2 || opc == 0#2 && (size == 2#2 || size == 3#2))) = true) :
    Body (decode_str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register Rt Rn S x Rm opc size) []
      (.vstr (2 ^ vScale opc size) Rt.toNat (.idx (orSp Rn) Rm.toNat (mrExt x) (if S = 1#1 then vScale opc size else 0))) none := by
  obtain ⟨hx, ok⟩ := Bool.and_eq_true_iff.1 ok
  have h1 := mr_bit x hx
  rcases bv1 S with rfl | rfl <;> rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp at ok <;>
    refine .via (xVstReg Rt Rn Rm x _ _ (by decide) true) fun σ c _ Q q => ?_
  all_goals
    sail_run [h1] using [mrDecode hx] until [execute_aarch64_instrs_memory_single_simdfp_register]
    exact q

theorem xSt2 (t n : BitVec 5) (b : Nat) (hb : b = 4 ∨ b = 8) :
    Body (execute_aarch64_instrs_memory_vector_multiple_no_wb 128 (16 / b : Nat) (8 * b) 31 .MemOp_STORE n.toNat false 1 2 t.toNat true true) []
      (.stn ⟨8 * b, 16 / b⟩ (regList t.toNat 2) (mode true true n 32#64)) none := by
  open_body
  have t0 : t.toNat % 32 = t.toNat := Nat.mod_eq_of_lt t.isLt
  rcases hb with rfl | rfl <;> simp only [A64.sem, Arr.bits, regList, wordsOfElements, List.range, List.range.loop, List.map, List.length, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, t0] at h1 <;>
    rcases orSp_cases n with ⟨hn, e⟩ | ⟨hn, e⟩ <;> simp [mode, e, storeFrom, Addr.eval, Addr.writes, Addr.base, base_lt, req_lt, hn, ours, Option.bind_eq_some_iff] at h1
  all_goals
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
    open_access
    try (simp only [BitVec.add_zero] at ha; have al' : BitVec.toNat a % 16 = 0 := ha ▸ al)
    try simp only [BitVec.add_zero] at ha
    have t1 : (t.toNat + 1) % 32 < 32 := by omega
    ours_simp [hr.sp, hr.x, ← ha, pack, List.range, List.range.loop, orAll, seval, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hr.el, tr_eq, wide_narrow, BitVec.shiftLeft_zero]
    rw [show s.rip + 4#64 = s.rip + 4 from rfl]
    sail_run! [hc.el, hc.sample, hn, ← ha, modreg, tt0, t0] <;> post_store <;> regs_split <;> rfl

end SailArm
