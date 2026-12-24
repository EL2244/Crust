import SailArm.VdArith
/-! # ushl, sshl -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem vd_ofInt_shl (i : Int) (c : Nat) : BitVec.ofInt k (i * 2 ^ c) = BitVec.ofInt k i <<< c := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul]; congr 1
  rw [show (2 : Int) ^ c = ((2 ^ c : Nat) : Int) by simp, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp [BitVec.twoPow, Nat.shiftLeft_eq]
theorem vd_count : ∀ c : BitVec 8, (Op.eval .lts (c.signExtend 64) 0 0 = 0 ↔ 0 ≤ c.toInt) ∧
    (0 ≤ c.toInt → (((c.signExtend 64).extractLsb' 0 8).setWidth 64).toNat = c.toInt.toNat) ∧ (c.toInt < 0 → (0 - c.signExtend 64).toNat = (-c.toInt).toNat) := by decide +kernel
theorem vd_opshl (x : BitVec k) (c : W) (l : k ≤ 64) : (Op.eval .shl (x.setWidth 64) c 0).setWidth k = x <<< c.toNat := by
  simp only [Op.eval]; split
  · exact vd_shl x l
  · rw [BitVec.shiftLeft_eq_zero (by omega)]; simp
theorem vd_opshr (x : BitVec k) (c : W) (l : k ≤ 64) : (Op.eval .shr (x.setWidth 64) c 0).setWidth k = x >>> c.toNat := by
  simp only [Op.eval]; split
  · ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]; grind
  · rw [BitVec.ushiftRight_eq_zero (by omega)]; simp
theorem vd_opsar (x : BitVec k) (c : W) (l : k ≤ 64) (h0 : 0 < k) : (Op.eval .sar (x.signExtend 64) c 0).setWidth k = x.sshiftRight c.toNat := by
  simp only [Op.eval]
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend, BitVec.msb_eq_getLsbD_last]
  grind
/-- the value of vshl -/
theorem vd_vshl {x y : BitVec k} (sg : Bool) (hk : isEsize k) (ha : a.eval sym nx reg ld = x.setWidth 64) (hb : b.eval sym nx reg ld = y.setWidth 64) :
    ((vshl sg k a b).eval sym nx reg ld).setWidth k = if 0 ≤ (y.extractLsb' 0 8).toInt then x <<< (y.extractLsb' 0 8).toInt.toNat
      else if sg then x.sshiftRight (-(y.extractLsb' 0 8).toInt).toNat else x >>> (-(y.extractLsb' 0 8).toInt).toNat := by
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := hk
  obtain ⟨c1, c2, c3⟩ := vd_count (y.extractLsb' 0 8)
  ours_simp [vshl, eval_trunc, ha, hb, tr_eq, wide_narrow, slice_wide, c1]
  by_cases h : 0 ≤ (y.extractLsb' 0 8).toInt
  · rw [if_pos h, if_pos h, vd_opshl _ _ (by omega), c2 h]
  · rw [if_neg h, if_neg h]; cases sg <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [vd_opshr _ _ (by omega), c3 (by omega)]
    · rw [vd_opsar _ _ (by omega) (by omega), c3 (by omega)]
theorem xVUshl (d n m : BitVec 5) (uns : Bool) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd d.toNat N (N / k : Nat) k m.toNat n.toNat false false uns) []
      (.v3 (if uns then .ushl else .sshl) ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  have hb := arr_bits hN hk
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := hk
  cases uns <;> simp [A64.sem, vthree, isFloat, vwrite, Arr.bits, hb, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    apply WP.elems (p := Prod.fst) (k := k) (n := N / k)
    case hn => rw [Nat.mul_comm, hb]; exact Nat.le_refl _
    case q =>
      intro v hv
      sail_run; post_plain
      exact Regs.vec hr (BitVec.isLt _) hN hk ‹_› fun j hj => (hv j hj).symm
    intro e b he he1 he2
    have he3 : e * k + k ≤ 128 := by omega
    rw [vd_vshl _ hk (hr.el n.isLt hk he3) (hr.el m.isLt hk he3), slice_slice _ (by omega)]
    by_cases h : 0 ≤ ((V σ m.toNat).extractLsb' (e * k) 8).toInt
    all_goals
      sail_run [Nat.add_zero, h]
      refine ⟨rfl, _, rfl, ?_⟩
      simp only [Nat.add_zero, h, if_true, if_false, vd_ofInt_shl, ofInt_ushr, ofInt_sshr, BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true]
theorem vUshl (Rd Rn : BitVec 5) (S R : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok' : (S == 0#1 && R == 0#1 && (size != 3#2 || Q == 1#1)) = true) :
    Body (decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd Rd Rn S R Rm size U Q) []
      (.v3 (if U == 1#1 then .ushl else .sshl) ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xVUshl _ _ _ _ _ _ (qBits_cases Q) (vd_esize size)) fun σ c _ K q => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at ok'
  obtain ⟨⟨rfl, rfl⟩, ok⟩ := ok'
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd

end SailArm
