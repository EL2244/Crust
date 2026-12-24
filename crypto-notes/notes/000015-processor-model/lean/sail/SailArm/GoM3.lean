import SailArm.GoM1
import SailArm.GoM2
/-! # ld1r, ld1 of one element, st1 of whole registers: decoding -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 1000000

set_option hygiene false in
macro "gm_el " m:term:max post:term:max tc:term:max : tactic => `(tactic| (
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rfl, rfl⟩, ok⟩ := ok
  rcases bv3 opcode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try (simp [st1Ok] at ok; done)) <;>
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv1 S with rfl | rfl <;> (try (simp [st1Ok] at ok; done)) <;> skip
  all_goals
    refine .via (xLd1El Rt Rn (if Q = 1#1 then 128 else 64) _ _ (by simp [isEsize, st1Size]) $m _ $post $tc (by decide) (by decide)) fun σ c _ K q => ?_
    rcases bv1 Q with rfl | rfl <;> sail_run until [execute_aarch64_instrs_memory_vector_single_no_wb] <;> exact q))
theorem gmElOff (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (o2 : BitVec 1) (R L Q : BitVec 1) (ok : (R == 0#1 && L == 1#1 && st1Ok size S opcode 0#1 0#1) = true) :
    Body (decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb Rt Rn size S opcode o2 R L Q) []
      (.ld1El (st1Size size opcode) Rt.toNat (st1Index size S opcode Q) (mode false false Rn 0)) none := by
  gm_el 0 false (Rn.toNat != 31)
theorem gmElPost (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Rm : BitVec 5) (R L Q : BitVec 1) (ok : (Rm == 31#5 && (R == 0#1 && L == 1#1 && st1Ok size S opcode 0#1 0#1)) = true) :
    Body (decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc Rt Rn size S opcode Rm R L Q) []
      (.ld1El (st1Size size opcode) Rt.toNat (st1Index size S opcode Q) (mode true true Rn (BitVec.ofNat 64 (st1Size size opcode / 8)))) none := by
  replace ok := Bool.and_eq_true_iff.1 ok
  obtain ⟨e, ok⟩ := ok
  cases eq_of_beq e
  gm_el 31 true true
set_option hygiene false in
macro "gm_rep_decode " m:term:max post:term:max tc:term:max : tactic => `(tactic| (
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := ok
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv1 Q with rfl | rfl
  all_goals
    refine .via (xLd1r Rt Rn _ _ (by decide) (by simp [isEsize]) 0 $m _ $post $tc (by decide) (by decide)) fun σ c _ K q => ?_
    sail_run until [execute_aarch64_instrs_memory_vector_single_no_wb]
    exact q))
theorem gmRepOff (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (o2 : BitVec 1) (R L Q : BitVec 1) (ok : (R == 0#1 && L == 1#1 && opcode == 6#3 && S == 0#1) = true) :
    Body (decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb Rt Rn size S opcode o2 R L Q) []
      (.ld1r ⟨8 * 2 ^ size.toNat, ld1Bits Q / (8 * 2 ^ size.toNat)⟩ Rt.toNat (mode false false Rn 0)) none := by
  gm_rep_decode 0 false (Rn.toNat != 31)
theorem gmRepPost (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Rm : BitVec 5) (R L Q : BitVec 1) (ok : (Rm == 31#5 && (R == 0#1 && L == 1#1 && opcode == 6#3 && S == 0#1)) = true) :
    Body (decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc Rt Rn size S opcode Rm R L Q) []
      (.ld1r ⟨8 * 2 ^ size.toNat, ld1Bits Q / (8 * 2 ^ size.toNat)⟩ Rt.toNat (mode true true Rn (BitVec.ofNat 64 (8 * 2 ^ size.toNat / 8)))) none := by
  replace ok := Bool.and_eq_true_iff.1 ok
  obtain ⟨e, ok⟩ := ok
  cases eq_of_beq e
  gm_rep_decode 31 true true

set_option hygiene false in
macro "gm_st " m:term:max post:term:max tc:term:max : tactic => `(tactic| (
  simp only [gmStOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rfl, rfl⟩, ((rfl | rfl) | rfl) | rfl⟩ := ok <;> rcases bv1 Q with rfl | rfl
  all_goals
    refine .via (xSt1m Rt Rn _ 8 _ (by decide) rfl (by decide) $m _ $post $tc (by decide) (by decide)) fun σ c _ K q => ?_
    sail_run until [execute_aarch64_instrs_memory_vector_multiple_no_wb]
    exact q))
theorem gmStOff (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (L Q : BitVec 1) (ok : gmStOk size opcode L = true) :
    Body (decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb Rt Rn size opcode L Q) []
      (.st1 ⟨64, ld1Bits Q / 64⟩ (regList Rt.toNat (ld1Regs opcode)) (mode false false Rn 0)) none := by
  gm_st 0 false (Rn.toNat != 31)
theorem gmStPost (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (Rm : BitVec 5) (L Q : BitVec 1) (ok : (Rm == 31#5 && gmStOk size opcode L) = true) :
    Body (decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt Rn size opcode Rm L Q) []
      (.st1 ⟨64, ld1Bits Q / 64⟩ (regList Rt.toNat (ld1Regs opcode)) (mode true true Rn (BitVec.ofNat 64 (ld1Regs opcode * ld1Bits Q / 8)))) none := by
  replace ok := Bool.and_eq_true_iff.1 ok
  obtain ⟨e, ok⟩ := ok
  cases eq_of_beq e
  gm_st 31 true true

end SailArm
