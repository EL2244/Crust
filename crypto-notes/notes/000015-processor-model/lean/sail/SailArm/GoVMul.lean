import SailArm.LanesMul
/-! # mull, mlal, mlsl on vectors; xtn -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem subr7 (i : Int) : @Eq (BitVec 8) (integer_subrange i 7 0) (BitVec.ofInt 8 i) := by simpa using subrange_low i 7 8 rfl
theorem gvSize : ∀ size : BitVec 2, (size != 3#2) = true → sizeBits size = 8 ∨ sizeBits size = 16 ∨ sizeBits size = 32 := by decide
theorem xMullV (d n m : BitVec 5) (up uns : Bool) (k : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product d.toNat 64 (64 / k : Nat) k m.toNat n.toNat (if up then 1 else 0) uns) []
      (.vlong (if uns then .umull else .smull) up ⟨2 * k, 64 / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  cases up <;> cases uns <;> rcases hk' with rfl | rfl | rfl <;>
    simp [A64.sem, vlong, wideFirst, longEl, Arr.ok, Arr.bits, vwrite, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr7, subr15, subr31, subr63]
    lanes_each _ _ [op_mul, narrow_mul, ofInt_mul_u, ofInt_mul_s, narrow_sext, tr_eq, Nat.add_zero]
theorem xMlalV (d n m : BitVec 5) (up sub uns : Bool) (k : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum d.toNat 64 (64 / k : Nat) k m.toNat n.toNat (if up then 1 else 0) sub uns) []
      (.vlong (if sub then (if uns then .umlsl else .smlsl) else (if uns then .umlal else .smlal)) up ⟨2 * k, 64 / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  cases up <;> cases sub <;> cases uns <;> rcases hk' with rfl | rfl | rfl <;>
    simp [A64.sem, vlong, wideFirst, longEl, Arr.ok, Arr.bits, vwrite, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr7, subr15, subr31, subr63]
    lanes_each _ _ [op_mul, narrow_mul, ofInt_mul_u, ofInt_mul_s, narrow_sext, tr_eq, Nat.add_zero]
theorem xXtn (d n : BitVec 5) (up : Bool) (k : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_arithmetic_unary_extract_nosat d.toNat 64 (64 / k : Nat) k n.toNat (if up then 1 else 0)) []
      (.vunary .xtn up ⟨k, (if up then 128 else 64) / k⟩ d.toNat n.toNat) none := by
  open_body
  cases up <;> rcases hk' with rfl | rfl | rfl <;> simp [A64.sem, vunary, Arr.ok, Arr.bits, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr7, subr15, subr31, subr63]
    lanes_each _ _ [Nat.add_zero]
set_option hygiene false in
macro "gv_decode " f:ident : tactic => `(tactic| (
  rcases bv2 size with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;> rcases bv1 Q with rfl | rfl <;> sail_run until [$f] <;> exact q))
theorem mullV (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2) = true) :
    Body (decode_smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product Rd Rn Rm size U Q) []
      (.vlong (if U == 1#1 then .umull else .smull) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xMullV _ _ _ _ _ _ (gvSize _ ok)) fun σ c _ K q => ?_
  gv_decode execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product
theorem mlalV (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2) = true) :
    Body (decode_smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum Rd Rn o1 Rm size U Q) []
      (.vlong (if o1 == 1#1 then (if U == 1#1 then .umlsl else .smlsl) else (if U == 1#1 then .umlal else .smlal)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩
        Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xMlalV _ _ _ _ _ _ _ (gvSize _ ok)) fun σ c _ K q => ?_
  gv_decode execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
theorem xtnV (Rd Rn : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (ok : (size != 3#2) = true) :
    Body (decode_xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat Rd Rn size Q) []
      (.vunary .xtn (Q == 1#1) ⟨sizeBits size, (if Q == 1#1 then 128 else 64) / sizeBits size⟩ Rd.toNat Rn.toNat) none := by
  refine .via (xXtn _ _ _ _ (gvSize _ ok)) fun σ c _ K q => ?_
  gv_decode execute_aarch64_instrs_vector_arithmetic_unary_extract_nosat

end SailArm
