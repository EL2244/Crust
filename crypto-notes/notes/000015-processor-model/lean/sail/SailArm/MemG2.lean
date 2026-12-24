import SailArm.MemG
/-! # Loads and stores of one general register: decoding -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem xSt' (t n : BitVec 5) (b : Nat) (hb : isBytes b) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (8 * b) .MemOp_STORE n.toNat false o post (if b = 8 then 64 else 32) false false t.toNat tc false wb) []
      (.st b t.toNat (mode wb post n o)) none := xSt t n b hb _ wb post tc o hp
theorem xStu' (t n : BitVec 5) (b : Nat) (hb : isBytes b) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) (hw : wb = false) :
    Body (execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (8 * b) .MemOp_STORE n.toNat false o post (if b = 8 then 64 else 32) false false t.toNat tc false wb) []
      (.st b t.toNat (mode wb post n o)) none := xStu t n b hb _ wb post tc o hp hw
theorem oneOff (Rt Rn : BitVec 5) (imm : BitVec 12) (opc size : BitVec 2) (ok : oneOk false Rt Rn opc size = true) :
    Body (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm opc size) [] (oneIns Rt opc size (mode false false Rn (imm.setWidth 64 <<< size.toNat))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [oneOk, ← BitVec.toNat_inj] at ok <;>
  first | refine .via (xSt' Rt Rn _ (by simp [isBytes]) _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xLd Rt Rn _ (by simp [isBytes]) _ _ _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx]
    exact q
theorem onePre (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) (ok : oneOk true Rt Rn opc size = true) :
    Body (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx Rt Rn imm opc size) [] (oneIns Rt opc size (mode true false Rn (imm.signExtend 64))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [oneOk, ← BitVec.toNat_inj] at ok <;>
  first | refine .via (xSt' Rt Rn _ (by simp [isBytes]) _ _ true _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xLd Rt Rn _ (by simp [isBytes]) _ _ _ _ true _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx]
    exact q
theorem onePost (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) (ok : oneOk true Rt Rn opc size = true) :
    Body (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx Rt Rn imm opc size) [] (oneIns Rt opc size (mode true true Rn (imm.signExtend 64))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [oneOk, ← BitVec.toNat_inj] at ok <;>
  first | refine .via (xSt' Rt Rn _ (by simp [isBytes]) _ _ true _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xLd Rt Rn _ (by simp [isBytes]) _ _ _ _ true _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx]
    exact q
theorem oneUns (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) (ok : oneOk false Rt Rn opc size = true) :
    Body (decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal Rt Rn imm opc size) [] (oneIns Rt opc size (mode false false Rn (imm.signExtend 64))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [oneOk, ← BitVec.toNat_inj] at ok <;>
  first | refine .via (xStu' Rt Rn _ (by simp [isBytes]) _ _ (Rn.toNat != 31) _ (by decide) rfl) fun σ c _ Q q => ?_
        | refine .via (xLdu Rt Rn _ (by simp [isBytes]) _ _ _ _ (Rn.toNat != 31) _ (by decide) rfl) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal]
    exact q

end SailArm
