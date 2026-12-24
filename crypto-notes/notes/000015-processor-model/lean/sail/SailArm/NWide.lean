import SailArm.NWide1
import SailArm.NWide2
import SailArm.NWide3
import Isa.A64.Forms.Wide
/-! # Widening, narrowing and pairwise sums, sums across a vector: decoding -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem addWide (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2) = true) :
    Body (decode_saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide Rd Rn o1 Rm size U Q) []
      (.vlong (if o1 == 1#1 then (if U == 1#1 then .usubw else .ssubw) else (if U == 1#1 then .uaddw else .saddw)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xAddWide _ _ _ _ _ _ _ (gvSize _ ok)) fun σ c _ K q => ?_
  gv_decode execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
theorem addLong (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2) = true) :
    Body (decode_saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long Rd Rn o1 Rm size U Q) []
      (.vlong (if o1 == 1#1 then (if U == 1#1 then .usubl else .ssubl) else (if U == 1#1 then .uaddl else .saddl)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xAddLong _ _ _ _ _ _ _ (gvSize _ ok)) fun σ c _ K q => ?_
  gv_decode execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
theorem addhn (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2 && o1 == 0#1 && U == 0#1 && Q == 0#1) = true) :
    Body (decode_addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow Rd Rn o1 Rm size U Q) []
      (.addhn ⟨sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨ok, rfl⟩, rfl⟩, rfl⟩ := ok
  refine .via (xAddhn _ _ _ _ (gvSize _ ok)) fun σ c _ K q => ?_
  rcases bv2 size with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;>
    sail_run until [execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow] <;> exact q
theorem addp (Rd Rn Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (ok : (size != 3#2 || Q == 1#1) = true) :
    Body (decode_addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair Rd Rn Rm size Q) []
      (.v3 .addp ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xAddp _ _ _ _ _ (qBits_cases Q) (by unfold isEsize; clear ok; revert size; decide) (by revert size Q; decide)) fun σ c _ K q => ?_
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv1 Q with rfl | rfl <;>
    first | (exact absurd ok (by decide)) | (sail_run until [execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair]; exact q)
theorem uhadd (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2 && U == 1#1) = true) :
    Body (decode_uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating Rd Rn Rm size U Q) []
      (.v3 .uhadd ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨ok, rfl⟩ := ok
  refine .via (xUhadd _ _ _ _ _ (qBits_cases Q) (gvSize _ ok)) fun σ c _ K q => ?_
  gv_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
theorem nw_four : ∀ (size : BitVec 2) (Q : BitVec 1), (size != 3#2) = true → (size != 2#2 || Q == 1#1) = true → 4 ≤ qBits Q / sizeBits size := by decide
set_option hygiene false in
macro "nw_decode " f:ident : tactic => `(tactic| (
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv1 Q with rfl | rfl <;>
    first | (exact absurd ok (by decide)) | (exact absurd ok' (by decide)) | (sail_run until [$f:ident]; exact q)))
theorem uaddlv (Rd Rn : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2 && (size != 2#2 || Q == 1#1) && U == 1#1) = true) :
    Body (decode_uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long Rd Rn size U Q) []
      (.across .uaddlv ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨ok, ok'⟩, rfl⟩ := ok
  refine .via (xUaddlv _ _ _ _ (qBits_cases Q) (gvSize _ ok) (nw_four _ _ ok ok')) fun σ c _ K q => ?_
  nw_decode execute_aarch64_instrs_vector_reduce_add_long
theorem umaxv (Rd Rn : BitVec 5) (op : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2 && (size != 2#2 || Q == 1#1) && U == 1#1 && op == 0#1) = true) :
    Body (decode_umaxv_advsimd_aarch64_instrs_vector_reduce_int_max Rd Rn op size U Q) []
      (.across .umaxv ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨ok, ok'⟩, rfl⟩, rfl⟩ := ok
  refine .via (xUmaxv _ _ _ _ (qBits_cases Q) (gvSize _ ok) (nw_four _ _ ok ok')) fun σ c _ K q => ?_
  nw_decode execute_aarch64_instrs_vector_reduce_int_max

end SailArm
