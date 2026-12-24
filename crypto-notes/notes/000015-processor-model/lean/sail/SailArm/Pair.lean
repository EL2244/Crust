import SailArm.Mem
/-! # ldp, ldpsw, stp -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem xLdp (t t2 n : BitVec 5) (big wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_pair_general_post_idx (width big) .MemOp_LOAD n.toNat false o post false false t.toNat t2.toNat tc false wb) []
      (.ldp (if big then 8 else 4) t.toNat t2.toNat (mode wb post n o)) none := by
  open_body
  cases big <;> modes n
  all_goals
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
    open_access
    sail_run! [width, hc.el, hc.sample, hn, ← ha] <;> post_plain <;> ours_simp [hr.sp, hr.x, ← ha] <;> wb_last <;> regs_split <;> first | load_vals 8 [] | load_vals 16 []

theorem xLdpsw (t t2 n : BitVec 5) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_pair_general_post_idx 32 .MemOp_LOAD n.toNat false o post false true t.toNat t2.toNat tc false wb) []
      (.ldpsw t.toNat t2.toNat (mode wb post n o)) none := by
  open_body
  modes n
  all_goals
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
    open_access
    sail_run! [width, hc.el, hc.sample, hn, ← ha] <;> post_plain <;> ours_simp [hr.sp, hr.x, ← ha] <;> wb_last <;> regs_split <;> load_vals 8 []

theorem xStp (t t2 n : BitVec 5) (big wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_pair_general_post_idx (width big) .MemOp_STORE n.toNat false o post false false t.toNat t2.toNat tc false wb) []
      (.stp (if big then 8 else 4) t.toNat t2.toNat (mode wb post n o)) none := by
  open_body
  cases big <;> modes n
  all_goals
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
    open_access
    ours_simp [hr.sp, hr.x, hr.rd, ← ha]
    sail_run! [width, hc.el, hc.sample, hn, ← ha] <;> post_store <;> regs_split <;> rfl

set_option hygiene false in
macro "pair_decode " tc:term : tactic => `(tactic| (
  rcases bv1 L with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [pairOk, ← BitVec.toNat_inj] at ok <;>
  first | refine .via (xStp Rt Rt2 Rn _ _ _ $tc _ (by decide)) fun σ c _ Q q => ?_ | refine .via (xLdpsw Rt Rt2 Rn _ _ $tc _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xLdp Rt Rt2 Rn _ _ _ $tc _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_pair_general_post_idx]
    exact q))
theorem pairOff (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) (ok : pairOk false Rt Rn Rt2 L opc = true) :
    Body (decode_ldp_gen_aarch64_instrs_memory_pair_general_offset Rt Rn Rt2 imm7 L opc) [] (pairIns false false Rt Rn Rt2 imm7 L opc) none := by
  pair_decode (Rn.toNat != 31)
theorem pairPre (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) (ok : pairOk true Rt Rn Rt2 L opc = true) :
    Body (decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx Rt Rn Rt2 imm7 L opc) [] (pairIns true false Rt Rn Rt2 imm7 L opc) none := by
  pair_decode true
theorem pairPost (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) (ok : pairOk true Rt Rn Rt2 L opc = true) :
    Body (decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx Rt Rn Rt2 imm7 L opc) [] (pairIns true true Rt Rn Rt2 imm7 L opc) none := by
  pair_decode true

end SailArm
