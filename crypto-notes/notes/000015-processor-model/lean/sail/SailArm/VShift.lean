import SailArm.Asl
/-! # Shifts of vectors by a constant -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem ofInt_ushr (x : BitVec k) (sh : Nat) : BitVec.ofInt k ((x.toNat : Int) / 2 ^ sh) = x >>> sh := by
  rw [show ((x.toNat : Int) / 2 ^ sh) = ((x.toNat / 2 ^ sh : Nat) : Int) by simp, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)]
theorem ofInt_sshr (x : BitVec k) (sh : Nat) : BitVec.ofInt k (x.toInt / 2 ^ sh) = x.sshiftRight sh := by
  rw [BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow]; simp
theorem narrow_ushr (x : BitVec k) (hk : k ≤ 64) (h : sh ≤ k) : (if sh = k then 0#64 else x.setWidth 64 >>> sh).setWidth k = x >>> sh := by
  ext i hi; split <;> simp [← BitVec.getLsbD_eq_getElem, hi] <;> grind
theorem narrow_sar (x : BitVec k) (hk : k ≤ 64) (h0 : 0 < k) : (Op.eval .sar (x.signExtend 64) (BitVec.ofNat 64 (min sh (k - 1))) 0).setWidth k = x.sshiftRight sh := by
  simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show min sh (k - 1) < 2 ^ 64 by omega), show min (min sh (k - 1)) 63 = min sh (k - 1) by omega]
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend, BitVec.msb_eq_getLsbD_last]
  grind

theorem xRight (d n : BitVec 5) (acc uns : Bool) (N k sh : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_shift_right_sisd acc d.toNat N (N / k : Nat) k n.toNat false sh uns) [] (.vshift (rightOp acc uns) false ⟨k, N / k⟩ d.toNat n.toNat sh) none := by
  open_body
  have hb := arr_bits hN hk
  cases acc <;> cases uns <;> simp [A64.sem, vshift, rightOp, vwrite, Arr.bits, hb, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    vec_loop Prod.snd []
    have l : k ≤ 64 := by unfold isEsize at hk; omega
    ours_simp [hr.el (hk := hk), narrow_add, wide_narrow, narrow_ushr, narrow_sar, ofInt_ushr, ofInt_sshr, slice_zeros, BitVec.zero_add]

theorem hsb4 (immh : BitVec 4) (h : immh ≠ 0#4) : _shl_int_general 8 (HighestSetBit immh) = immhSize immh := by
  revert immh; decide +kernel
theorem immh_esize (immh : BitVec 4) : isEsize (immhSize immh) := by unfold isEsize; revert immh; decide
theorem qBits_cases (Q) : qBits Q = 64 ∨ qBits Q = 128 := by revert Q; decide
theorem immh_q : ∀ (immh : BitVec 4) (Q : BitVec 1), (Q == 1#1 || !immh.getLsbD 3) = true → ¬ (immh.extractLsb' 3 1 +++ Q = 2#2) := by decide
theorem immh_count : ∀ (immh : BitVec 4) (Q : BitVec 1), fdiv_int (if Q = 1#1 then 128 else 64) (immhSize immh) = (qBits Q / immhSize immh : Nat) := by decide
theorem immh_right : ∀ (immh : BitVec 4) (immb : BitVec 3), (immhSize immh : Int) * 2 - (immh +++ immb).toNat = (2 * immhSize immh - (immh +++ immb).toNat : Nat) := by decide
theorem qBits_int : ∀ Q : BitVec 1, (if Q = 1#1 then 128 else 64 : Int) = qBits Q := by decide
theorem right (Rd Rn : BitVec 5) (o0 o1 : BitVec 1) (immb : BitVec 3) (immh : BitVec 4) (U Q : BitVec 1) (ok : (o1 == 0#1 && immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3)) = true) :
    Body (decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd Rd Rn o0 o1 immb immh U Q) []
      (.vshift (rightOp (o0 == 1#1) (U == 1#1)) false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat (2 * immhSize immh - (immh +++ immb).toNat)) none := by
  refine .via (xRight _ _ _ _ _ _ _ (qBits_cases Q) (immh_esize immh)) fun σ c _ K q => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨rfl, h0⟩, hq⟩ := ok
  sail_run [h0, immh_q immh Q hq, hsb4 immh h0, immh_right, qBits_int, ← immh_count] until [execute_aarch64_instrs_vector_shift_right_sisd]
  simpa only [← immh_count, qBits_int] using q

end SailArm
