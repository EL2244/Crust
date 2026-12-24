import SailArm.LanesMul
import Isa.A64.Forms.Sat
/-! # sdot, udot -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem dot_add (a b : Int) : BitVec.ofInt 32 (a + b) = BitVec.ofInt 32 a + BitVec.ofInt 32 b := BitVec.ofInt_add ..
theorem dot_zero : BitVec.ofInt 32 0 = 0#32 := rfl
set_option hygiene false in
macro "dot_body" : tactic => `(tactic| (
  open_body
  cases q <;> cases sg <;> simp [A64.sem, vwrite, Arr.ok, Arr.bits, List.range, List.range.loop, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    lanes_each _ 32 [op_mul, narrow_mul, dot_add, dot_zero, ofInt_mul_u, ofInt_mul_s, narrow_sext, BitVec.add_assoc, BitVec.zero_add, Nat.add_zero]))
theorem xDotV (d n m : BitVec 5) (sg q : Bool) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp d.toNat (if q then 128 else 64) (if q then 4 else 2) 32 m.toNat n.toNat sg) [.dot]
      (.dot sg q d.toNat n.toNat m.toNat none) none := by dot_body
theorem xDotEl (d n m : BitVec 5) (sg q : Bool) (i : Nat) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_element_dotp d.toNat (if q then 128 else 64) (if q then 4 else 2) 32 i m.toNat n.toNat sg) [.dot]
      (.dot sg q d.toNat n.toNat m.toNat (some i)) none := by rcases hi with rfl | rfl | rfl | rfl <;> dot_body

theorem dotV (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size == 2#2) = true) :
    Body (decode_sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp Rd Rn Rm size U Q) [.dot]
      (.dot (U == 0#1) (Q == 1#1) Rd.toNat Rn.toNat Rm.toNat none) none := by
  cases eq_of_beq ok
  refine .via (xDotV _ _ _ _ _) fun σ c F K q => ?_
  have t := c.toTotal; have f : feat σ .FEAT_DotProd = true := F .dot (.head _)
  rcases bv1 Q with rfl | rfl <;> sail_run [f] until [execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp] <;> exact q
theorem dotEl (Rd Rn : BitVec 5) (H : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) (ok : (size == 2#2) = true) :
    Body (decode_sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp Rd Rn H Rm M L size U Q) [.dot]
      (.dot (U == 0#1) (Q == 1#1) Rd.toNat Rn.toNat (M ++ Rm).toNat (some (H ++ L).toNat)) none := by
  cases eq_of_beq ok
  refine .via (xDotEl _ _ (M ++ Rm) _ _ _ (by have := (H ++ L).isLt; omega)) fun σ c F K q => ?_
  have t := c.toTotal; have f : feat σ .FEAT_DotProd = true := F .dot (.head _)
  rcases bv1 Q with rfl | rfl <;> sail_run [f] until [execute_aarch64_instrs_vector_arithmetic_binary_element_dotp] <;> exact q

end SailArm
