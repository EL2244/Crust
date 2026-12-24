import SailArm.MemR
import SailArm.MemV
/-! # Loads of vector registers with a register offset -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem xVldReg (t n m : BitVec 5) (x : BitVec 3) (k b : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16) (tc : Bool) :
    Body (execute_aarch64_instrs_memory_single_simdfp_register (8 * b) (mrTy x) m.toNat .MemOp_LOAD n.toNat false false k t.toNat tc false) []
      (.vldr b t.toNat (.idx (orSp n) m.toNat (mrExt x) k)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> mr_open
  all_goals
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
    rw [eval_add] at ha
    open_does
    rw [mrEval hr _ _ (by omega)] at ha
    have c : Can T (·.r) _ _ := A
    try (have al : (get σ SP_EL0).toNat % 16 = 0 := by rw [← hr.sp]; exact sp_aligned (rq _ (.head _)))
    ours_simp [hr.sp, hr.x] at ha
    sail_run! [hc.el, hc.sample, hn, ← ha] using [mrExtend x] <;> post_plain <;> ours_simp [mv_vset32, mv_vset16, mv_vset8] <;> regs_split <;> first | rfl | (simp only [*]; load_vals 16 [mv_hi])
theorem vldReg (Rt Rn : BitVec 5) (S : BitVec 1) (x : BitVec 3) (Rm : BitVec 5) (opc size : BitVec 2)
    (ok : (x.getLsbD 1 && (opc == 3#2 && size == 0#2 || opc == 1#2)) = true) :
    Body (decode_ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register Rt Rn S x Rm opc size) []
      (.vldr (2 ^ vregLog opc size) Rt.toNat (.idx (orSp Rn) Rm.toNat (mrExt x) (if S = 1#1 then vregLog opc size else 0))) none := by
  obtain ⟨hx, ok⟩ := Bool.and_eq_true_iff.1 ok
  have h1 := mr_bit x hx
  rcases bv1 S with rfl | rfl <;> rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp at ok <;>
    refine .via (xVldReg Rt Rn Rm x _ _ (by decide) true) fun σ c _ Q q => ?_
  all_goals
    sail_run [h1] using [mrDecode hx] until [execute_aarch64_instrs_memory_single_simdfp_register]
    exact q

end SailArm
