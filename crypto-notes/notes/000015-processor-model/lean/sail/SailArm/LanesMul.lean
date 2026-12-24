import SailArm.LanesBase
/-! # mul, mla, mls, smull, smlal, smlsl and the unsigned forms, by element -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem ofInt_mul_nat (x y : BitVec k) : BitVec.ofInt k ((x.toNat : Int) * y.toNat) = x * y := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
theorem narrow_mul (x y : W) (h : w ≤ 64) : (x * y).setWidth w = x.setWidth w * y.setWidth w := BitVec.setWidth_mul _ _ h
theorem ofInt_mul_u (x y : BitVec k) : BitVec.ofInt n ((x.toNat : Int) * y.toNat) = x.setWidth n * y.setWidth n := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
theorem ofInt_mul_s (x y : BitVec k) : BitVec.ofInt n (x.toInt * y.toInt) = x.signExtend n * y.signExtend n := BitVec.ofInt_mul ..
theorem narrow_sext (x : BitVec k) (h : n ≤ 64) : (x.signExtend 64).setWidth n = x.signExtend n := setWidth_ofInt _ h

theorem xMulEl (d n m : BitVec 5) (N k I i : Nat) (hN : N = 64 ∨ N = 128) (hk' : k = 16 ∨ k = 32) (hI : I = 64 ∨ I = 128) (hi : i * k + k ≤ I) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_element_mul_int d.toNat N (N / k : Nat) k I i m.toNat n.toNat) [] (.v3el .mul ⟨k, N / k⟩ d.toNat n.toNat m.toNat i) none := by
  open_body
  rcases hN with rfl | rfl <;> rcases hk' with rfl | rfl <;>
    simp [A64.sem, vthreeEl, isFloat, Arr.ok, Arr.bits, v3el, vwrite, List.range, List.range.loop, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr15, subr31, subr63]
    lanes_each _ _ [op_mul, narrow_mul, ofInt_mul_nat]
theorem xMlaEl (d n m : BitVec 5) (sub : Bool) (N k I i : Nat) (hN : N = 64 ∨ N = 128) (hk' : k = 16 ∨ k = 32) (hI : I = 64 ∨ I = 128) (hi : i * k + k ≤ I) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int d.toNat N (N / k : Nat) k I i m.toNat n.toNat sub) []
      (.v3el (if sub then .mls else .mla) ⟨k, N / k⟩ d.toNat n.toNat m.toNat i) none := by
  open_body
  cases sub <;> rcases hN with rfl | rfl <;> rcases hk' with rfl | rfl <;>
    simp [A64.sem, vthreeEl, isFloat, Arr.ok, Arr.bits, v3el, vwrite, List.range, List.range.loop, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr15, subr31, subr63]
    lanes_each _ _ [op_mul, narrow_mul, ofInt_mul_nat]
theorem xMullEl (d n m : BitVec 5) (up uns : Bool) (k I i : Nat) (hk' : k = 16 ∨ k = 32) (hI : I = 64 ∨ I = 128) (hi : i * k + k ≤ I) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_element_mul_long d.toNat 64 (64 / k : Nat) k I i m.toNat n.toNat (if up then 1 else 0) uns) []
      (.vlongEl (if uns then .umull else .smull) up ⟨2 * k, 64 / k⟩ d.toNat n.toNat m.toNat i) none := by
  open_body
  cases up <;> cases uns <;> rcases hk' with rfl | rfl <;>
    simp [A64.sem, vlong, wideFirst, longEl, Arr.ok, Arr.bits, vwrite, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr15, subr31, subr63]
    lanes_each _ _ [op_mul, narrow_mul, ofInt_mul_u, ofInt_mul_s, narrow_sext, tr_eq, Nat.add_zero]
theorem xMlalEl (d n m : BitVec 5) (up sub uns : Bool) (k I i : Nat) (hk' : k = 16 ∨ k = 32) (hI : I = 64 ∨ I = 128) (hi : i * k + k ≤ I) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long d.toNat 64 (64 / k : Nat) k I i m.toNat n.toNat (if up then 1 else 0) sub uns) []
      (.vlongEl (if sub then (if uns then .umlsl else .smlsl) else (if uns then .umlal else .smlal)) up ⟨2 * k, 64 / k⟩ d.toNat n.toNat m.toNat i) none := by
  open_body
  cases up <;> cases sub <;> cases uns <;> rcases hk' with rfl | rfl <;>
    simp [A64.sem, vlong, wideFirst, longEl, Arr.ok, Arr.bits, vwrite, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr15, subr31, subr63]
    lanes_each _ _ [op_mul, narrow_mul, ofInt_mul_u, ofInt_mul_s, narrow_sext, tr_eq, Nat.add_zero]

theorem elt_size : ∀ size : BitVec 2, (size == 1#2 || size == 2#2) = true → sizeBits size = 16 ∨ sizeBits size = 32 := by decide
theorem elt_fits : ∀ (H M L : BitVec 1) (size : BitVec 2), (size == 1#2 || size == 2#2) = true → eltIndex H M L size * sizeBits size + sizeBits size ≤ qBits H := by decide
set_option hygiene false in
macro "elt_decode " f:ident : tactic => `(tactic| (
  rcases bv2 size with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;> rcases bv1 Q with rfl | rfl <;> rcases bv1 H with rfl | rfl <;>
    sail_run until [$f] <;> exact q))
theorem mulEl (Rd Rn : BitVec 5) (H : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (Q : BitVec 1) (ok : (size == 1#2 || size == 2#2) = true) :
    Body (decode_mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int Rd Rn H Rm M L size Q) []
      (.v3el .mul ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size)) none := by
  refine .via (xMulEl _ _ _ _ _ _ _ (qBits_cases Q) (elt_size _ ok) (qBits_cases H) (elt_fits H M L _ ok)) fun σ c _ K q => ?_
  elt_decode execute_aarch64_instrs_vector_arithmetic_binary_element_mul_int
theorem mlaEl (Rd Rn : BitVec 5) (H : BitVec 1) (o2 : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (Q : BitVec 1) (ok : (size == 1#2 || size == 2#2) = true) :
    Body (decode_mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int Rd Rn H o2 Rm M L size Q) []
      (.v3el (if o2 == 1#1 then .mls else .mla) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size)) none := by
  refine .via (xMlaEl _ _ _ _ _ _ _ _ (qBits_cases Q) (elt_size _ ok) (qBits_cases H) (elt_fits H M L _ ok)) fun σ c _ K q => ?_
  elt_decode execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int
theorem mullEl (Rd Rn : BitVec 5) (H : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) (ok : (size == 1#2 || size == 2#2) = true) :
    Body (decode_smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long Rd Rn H Rm M L size U Q) []
      (.vlongEl (if U == 1#1 then .umull else .smull) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size)) none := by
  refine .via (xMullEl _ _ _ _ _ _ _ _ (elt_size _ ok) (qBits_cases H) (elt_fits H M L _ ok)) fun σ c _ K q => ?_
  elt_decode execute_aarch64_instrs_vector_arithmetic_binary_element_mul_long
theorem mlalEl (Rd Rn : BitVec 5) (H : BitVec 1) (o2 : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) (ok : (size == 1#2 || size == 2#2) = true) :
    Body (decode_smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long Rd Rn H o2 Rm M L size U Q) []
      (.vlongEl (if o2 == 1#1 then (if U == 1#1 then .umlsl else .smlsl) else (if U == 1#1 then .umlal else .smlal)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩
        Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size)) none := by
  refine .via (xMlalEl _ _ _ _ _ _ _ _ _ (elt_size _ ok) (qBits_cases H) (elt_fits H M L _ ok)) fun σ c _ K q => ?_
  elt_decode execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long

end SailArm
