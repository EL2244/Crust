import SailArm.GoVShift
/-! # Widening sums and differences: execution -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem nw_sub (a b : Int) : BitVec.ofInt n (a - b) = BitVec.ofInt n a - BitVec.ofInt n b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem nw_nat (x : BitVec k) : BitVec.ofInt n (x.toNat : Int) = x.setWidth n := by rw [gv_ofNat, BitVec.ofNat_toNat]
theorem nw_int (x : BitVec k) : BitVec.ofInt n x.toInt = x.signExtend n := rfl
set_option hygiene false in
macro "nw_long" : tactic => `(tactic| (
  open_body
  cases up <;> cases sub <;> cases uns <;> rcases hk' with rfl | rfl | rfl <;>
    simp [A64.sem, vlong, wideFirst, longEl, Arr.ok, Arr.bits, vwrite, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr7, subr15, subr31, subr63]
    lanes_each _ _ [BitVec.ofInt_add, nw_sub, nw_nat, nw_int, BitVec.signExtend_eq, BitVec.setWidth_eq, narrow_sext, tr_eq, Nat.add_zero]))
theorem xAddWide (d n m : BitVec 5) (up sub uns : Bool) (k : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide d.toNat 64 (64 / k : Nat) k m.toNat n.toNat (if up then 1 else 0) sub uns) []
      (.vlong (if sub then (if uns then .usubw else .ssubw) else (if uns then .uaddw else .saddw)) up ⟨2 * k, 64 / k⟩ d.toNat n.toNat m.toNat) none := by
  nw_long
theorem xAddLong (d n m : BitVec 5) (up sub uns : Bool) (k : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long d.toNat 64 (64 / k : Nat) k m.toNat n.toNat (if up then 1 else 0) sub uns) []
      (.vlong (if sub then (if uns then .usubl else .ssubl) else (if uns then .uaddl else .saddl)) up ⟨2 * k, 64 / k⟩ d.toNat n.toNat m.toNat) none := by
  nw_long

end SailArm
