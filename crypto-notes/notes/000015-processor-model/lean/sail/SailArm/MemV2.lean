import SailArm.MemV
/-! # Loads and stores of vector registers: decoding -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem vOneOff (Rt Rn : BitVec 5) (imm : BitVec 12) (opc size : BitVec 2) (ok : vOneOk opc size = true) :
    Body (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned Rt Rn imm opc size) [] (vOneIns Rt opc size (mode false false Rn (imm.setWidth 64 <<< vScale opc size))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;>
  first | refine .via (xVst0 Rt Rn _ (by decide) _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xVld0 Rt Rn _ (by decide) _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx]
    exact q
theorem vOnePre (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) (ok : vOneOk opc size = true) :
    Body (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx Rt Rn imm opc size) [] (vOneIns Rt opc size (mode true false Rn (imm.signExtend 64))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;>
  first | refine .via (xVst0 Rt Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xVld0 Rt Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx]
    exact q
theorem vOnePost (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) (ok : vOneOk opc size = true) :
    Body (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx Rt Rn imm opc size) [] (vOneIns Rt opc size (mode true true Rn (imm.signExtend 64))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;>
  first | refine .via (xVst0 Rt Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xVld0 Rt Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx]
    exact q
theorem vOneUns (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) (ok : vOneOk opc size = true) :
    Body (decode_ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal Rt Rn imm opc size) [] (vOneIns Rt opc size (mode false false Rn (imm.signExtend 64))) none := by
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;>
  first | refine .via (xVst1 Rt Rn _ (by decide) _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xVld1 Rt Rn _ (by decide) _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal]
    exact q
theorem vPairOff (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) (ok : ((opc == 1#2 || opc == 2#2) && (L == 0#1 || Rt != Rt2)) = true) :
    Body (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset Rt Rn Rt2 imm7 L opc) [] (vPairIns Rt Rt2 L opc (mode false false Rn (imm7.signExtend 64 <<< (2 + opc.toNat)))) none := by
  rcases bv1 L with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [← BitVec.toNat_inj] at ok <;>
  first | refine .via (xVstp Rt Rt2 Rn _ (by decide) _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xVldp Rt Rt2 Rn _ (by decide) _ _ (Rn.toNat != 31) _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_pair_simdfp_post_idx]
    exact q
theorem vPairPre (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) (ok : ((opc == 1#2 || opc == 2#2) && (L == 0#1 || Rt != Rt2)) = true) :
    Body (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx Rt Rn Rt2 imm7 L opc) [] (vPairIns Rt Rt2 L opc (mode true false Rn (imm7.signExtend 64 <<< (2 + opc.toNat)))) none := by
  rcases bv1 L with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [← BitVec.toNat_inj] at ok <;>
  first | refine .via (xVstp Rt Rt2 Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xVldp Rt Rt2 Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_pair_simdfp_post_idx]
    exact q
theorem vPairPost (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) (ok : ((opc == 1#2 || opc == 2#2) && (L == 0#1 || Rt != Rt2)) = true) :
    Body (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx Rt Rn Rt2 imm7 L opc) [] (vPairIns Rt Rt2 L opc (mode true true Rn (imm7.signExtend 64 <<< (2 + opc.toNat)))) none := by
  rcases bv1 L with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [← BitVec.toNat_inj] at ok <;>
  first | refine .via (xVstp Rt Rt2 Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
        | refine .via (xVldp Rt Rt2 Rn _ (by decide) _ _ true _ (by decide)) fun σ c _ Q q => ?_
  all_goals
    sail_run until [execute_aarch64_instrs_memory_pair_simdfp_post_idx]
    exact q

end SailArm
