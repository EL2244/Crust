import SailArm.LanesBase
/-! # ext, zip, uzp, trn -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem xExt (d n m : BitVec 5) (q : Bool) (k : Nat) :
    Body (execute_aarch64_instrs_vector_transfer_vector_extract d.toNat (if q then 128 else 64) m.toNat n.toNat ((k : Int) * 8)) [] (.vext q d.toNat n.toNat m.toNat k) none := by
  open_body
  cases q <;> simp [A64.sem, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    post_plain
    refine Regs.vec (k := 8) hr (by omega) (by omega) (.inl rfl) ‹_› fun j hj => ?_
    ours_simp [hr.el, show ((k : Int) * 8).toNat = k * 8 by omega]
    split <;> simp (disch := omega) only [BitVec.setWidth_setWidth_of_le, sail_simp] <;> congr 1 <;> omega
theorem ext (Rd Rn : BitVec 5) (imm4 : BitVec 4) (Rm : BitVec 5) (Q : BitVec 1) (ok : (Q == 1#1 || imm4.extractLsb' 3 1 == 0#1) = true) :
    Body (decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract Rd Rn imm4 Rm Q) [] (.vext (Q == 1#1) Rd.toNat Rn.toNat Rm.toNat imm4.toNat) none := by
  refine .via (xExt _ _ _ _ _) fun σ c _ K q => ?_
  rcases bv1 Q with rfl | rfl <;> simp at ok <;> sail_run [ok] until [execute_aarch64_instrs_vector_transfer_vector_extract] <;> exact q

set_option hygiene false in
macro "perm_body" : tactic => `(tactic| (
  open_body
  rcases bv1 Q with rfl | rfl <;> rcases bv2 size with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;> rcases bv1 op with rfl | rfl <;>
    simp [A64.sem, vthree, isFloat, Arr.ok, Arr.bits, permute, vwrite, sizeBits, qBits, List.range, List.range.loop, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    lanes_each _ _ []))
theorem zip (Rd Rn : BitVec 5) (op : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (ok : (size +++ Q != 6#3) = true) :
    Body (decode_zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip Rd Rn op Rm size Q) []
      (.v3 (if op == 1#1 then .zip2 else .zip1) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  perm_body
theorem uzp (Rd Rn : BitVec 5) (op : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (ok : (size +++ Q != 6#3) = true) :
    Body (decode_uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip Rd Rn op Rm size Q) []
      (.v3 (if op == 1#1 then .uzp2 else .uzp1) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  perm_body
theorem trn (Rd Rn : BitVec 5) (op : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (ok : (size +++ Q != 6#3) = true) :
    Body (decode_trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose Rd Rn op Rm size Q) []
      (.v3 (if op == 1#1 then .trn2 else .trn1) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  perm_body

end SailArm
