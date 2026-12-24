import SailArm.VdMove
import Isa.A64.Forms.Lanes
/-! # dup of an element, sli, sri, shifts of a d register -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem xDupEl (d n : BitVec 5) (N k I i : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (hI : I = 64 ∨ I = 128) (hi : i * k + k ≤ I) :
    Body (execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd d.toNat N (N / k : Nat) k I i n.toNat) [] (.dupEl ⟨k, N / k⟩ d.toNat n.toNat i) none := by
  open_body
  have hb := arr_bits hN hk
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := hk
  simp [A64.sem, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have b2 : ((i : Int) + 1) * k ≤ I := by rw [Int.add_mul, Int.one_mul]; exact_mod_cast hi
  have b3 : i * k + k ≤ 128 := by omega
  sail_run
  vec_loop (fun v => v) []
  ours_simp [hr.el (hk := hk), wide_narrow]
def dupBits (imm5 : BitVec 5) : Nat := if imm5.extractLsb' 4 1 = 1#1 then 128 else 64
theorem dup_in : ∀ imm5 : BitVec 5, imm5.extractLsb' 0 4 ≠ 0#4 → vdIdx imm5 * vdEl imm5 + vdEl imm5 ≤ dupBits imm5 := by decide
theorem dup_bits (imm5 : BitVec 5) : dupBits imm5 = 64 ∨ dupBits imm5 = 128 := by unfold dupBits; split <;> simp
theorem dupEl (Rd Rn imm5 : BitVec 5) (Q : BitVec 1) (ok : (imm5.extractLsb' 0 4 != 0#4 && (vdLog imm5 != 3 || Q == 1#1)) = true) :
    Body (decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd Rd Rn imm5 Q) []
      (.dupEl ⟨vdEl imm5, qBits Q / vdEl imm5⟩ Rd.toNat Rn.toNat (vdIdx imm5)) none := by
  simp only [Bool.and_eq_true, bne_iff_ne] at ok
  refine .via (xDupEl _ _ _ _ _ _ (qBits_cases Q) (vd_el imm5) (dup_bits imm5) (dup_in imm5 ok.1)) fun σ c _ K q => ?_
  have e := vd_lsb imm5 ok.1
  have o := ok.2
  obtain ⟨i0, i1, i2, i3⟩ := vd_idx imm5
  unfold vdIdx vdEl dupBits at q
  rcases bv1 (imm5.extractLsb' 4 1) with t | t <;> rcases vd_log imm5 with h | h | h | h <;> rw [h] at e o q <;> rcases bv1 Q with rfl | rfl <;>
    first | (exact absurd o (by decide)) | (first | rw [← i0] at q | rw [← i1] at q | rw [← i2] at q | rw [← i3] at q
                                            rw [t] at q
                                            sail_run [e, t] until [execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd]; exact q)
theorem dupScalar (Rd Rn imm5 : BitVec 5) (ok : (imm5.extractLsb' 0 4 == 8#4) = true) :
    Body (decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd Rd Rn imm5) [] (.dupEl ⟨64, 1⟩ Rd.toNat Rn.toNat (vdIdx imm5)) none := by
  rcases (by revert imm5; decide : imm5 = 8#5 ∨ imm5 = 24#5) with rfl | rfl
  · refine .via (xDupEl _ _ 64 64 64 0 (.inl rfl) (by simp [isEsize]) (.inl rfl) (by decide)) fun σ c _ K q => ?_
    sail_run until [execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd]; exact q
  · refine .via (xDupEl _ _ 64 64 128 1 (.inl rfl) (by simp [isEsize]) (.inr rfl) (by decide)) fun σ c _ K q => ?_
    sail_run until [execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd]; exact q

theorem ni_sli {sh : Nat} (x y : BitVec k) (l : k ≤ 64) (h : sh < k) : (x.setWidth 64 <<< sh ||| y.setWidth 64 &&& bitMask sh).setWidth k = y &&& ~~~(BitVec.allOnes k <<< sh) ||| x <<< sh := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
    bitMask, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  grind
theorem xSli (d n : BitVec 5) (N k sh : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_shift_left_insert_sisd d.toNat N (N / k : Nat) k n.toNat sh) [] (.vshift .sli false ⟨k, N / k⟩ d.toNat n.toNat sh) none := by
  open_body
  have hb := arr_bits hN hk
  have l : k ≤ 64 := by unfold isEsize at hk; omega
  simp [A64.sem, vshift, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run
  vec_loop Prod.fst []
  ours_simp [hr.el (hk := hk), ni_sli]
theorem sli (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) (ok : (immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3)) = true) :
    Body (decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd Rd Rn immb immh Q) []
      (.vshift .sli false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat ((immh +++ immb).toNat - immhSize immh)) none := by
  refine .via (xSli _ _ _ _ _ (qBits_cases Q) (immh_esize immh)) fun σ c _ K q => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨h0, hq⟩ := ok
  sail_run [h0, immh_q immh Q hq, hsb4 immh h0, vd_left immh immb h0, qBits_int, ← immh_count] until [execute_aarch64_instrs_vector_shift_left_insert_sisd]
  simpa only [← immh_count, qBits_int] using q

theorem ni_top (k sh i : Nat) (h : sh ≤ k) : (2 ^ k - 1 - (2 ^ (k - sh) - 1)).testBit i = (decide (k - sh ≤ i) && decide (i < k)) := by
  have e : 2 ^ k - 1 - (2 ^ (k - sh) - 1) = (2 ^ sh - 1) <<< (k - sh) := by
    have := Nat.two_pow_pos (k - sh)
    have e : 2 ^ k = 2 ^ sh * 2 ^ (k - sh) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.shiftLeft_eq, Nat.sub_mul, ← e]; omega
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]; grind
theorem ni_sri {sh : Nat} (x y : BitVec k) (l : k ≤ 64) (h : sh ≤ k) :
    ((if sh = k then 0#64 else x.setWidth 64 >>> sh) ||| y.setWidth 64 &&& BitVec.ofNat 64 (2 ^ k - 1 - (2 ^ (k - sh) - 1))).setWidth k = y &&& ~~~(BitVec.allOnes k >>> sh) ||| x >>> sh := by
  rw [BitVec.setWidth_or, narrow_ushr _ l h]
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ofNat, ni_top _ _ _ h]
  grind
theorem xSri (d n : BitVec 5) (N k sh : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_shift_right_insert_sisd d.toNat N (N / k : Nat) k n.toNat sh) [] (.vshift .sri false ⟨k, N / k⟩ d.toNat n.toNat sh) none := by
  open_body
  have hb := arr_bits hN hk
  have l : k ≤ 64 := by unfold isEsize at hk; omega
  simp [A64.sem, vshift, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run
  vec_loop Prod.fst []
  ours_simp [hr.el (hk := hk), ni_sri]
theorem sri (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) (ok : (immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3)) = true) :
    Body (decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd Rd Rn immb immh Q) []
      (.vshift .sri false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat (2 * immhSize immh - (immh +++ immb).toNat)) none := by
  refine .via (xSri _ _ _ _ _ (qBits_cases Q) (immh_esize immh)) fun σ c _ K q => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨h0, hq⟩ := ok
  sail_run [h0, immh_q immh Q hq, hsb4 immh h0, immh_right, qBits_int, ← immh_count] until [execute_aarch64_instrs_vector_shift_right_insert_sisd]
  simpa only [← immh_count, qBits_int] using q

theorem ni_one : ∀ (immh : BitVec 4) (immb : BitVec 3), immh.getLsbD 3 = true → immh.extractLsb' 3 1 = 1#1 ∧
    ((immh +++ immb).toNat : Int) - 64 = ((immh +++ immb).toNat - 64 : Nat) ∧ (128 : Int) - (immh +++ immb).toNat = (128 - (immh +++ immb).toNat : Nat) := by decide
theorem shlScalar (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (ok : immh.getLsbD 3 = true) :
    Body (decode_shl_advsimd_aarch64_instrs_vector_shift_left_sisd Rd Rn immb immh) [] (.vshift .shl false ⟨64, 1⟩ Rd.toNat Rn.toNat ((immh +++ immb).toNat - 64)) none := by
  refine .via (xVShl _ _ 64 64 _ (.inl rfl) (by simp [isEsize])) fun σ c _ K q => ?_
  obtain ⟨a, b, -⟩ := ni_one immh immb ok
  sail_run [a, b] until [execute_aarch64_instrs_vector_shift_left_sisd]
  exact q
theorem rightScalar (Rd Rn : BitVec 5) (o0 o1 : BitVec 1) (immb : BitVec 3) (immh : BitVec 4) (U : BitVec 1) (ok : (o1 == 0#1 && immh.getLsbD 3) = true) :
    Body (decode_sshr_advsimd_aarch64_instrs_vector_shift_right_sisd Rd Rn o0 o1 immb immh U) []
      (.vshift (rightOp (o0 == 1#1) (U == 1#1)) false ⟨64, 1⟩ Rd.toNat Rn.toNat (128 - (immh +++ immb).toNat)) none := by
  refine .via (xRight _ _ _ _ 64 64 _ (.inl rfl) (by simp [isEsize])) fun σ c _ K q => ?_
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl, ok⟩ := ok
  obtain ⟨a, -, b⟩ := ni_one immh immb ok
  sail_run [a, b] until [execute_aarch64_instrs_vector_shift_right_sisd]
  exact q

end SailArm
