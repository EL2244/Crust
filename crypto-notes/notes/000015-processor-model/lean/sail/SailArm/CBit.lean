import SailArm.Alu
/-! # ubfm, sbfm, bfm -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem cb_hsb64 : ∀ s : BitVec 6, HighestSetBit (1#1 +++ ~~~s) = 6 := by decide +kernel
theorem cb_hsb32 : ∀ s : BitVec 6, s.extractLsb' 5 1 = 0#1 → HighestSetBit (0#1 +++ ~~~s) = 5 := by decide +kernel
/-- the low k bits -/
def lowOnes (w k : Nat) : BitVec w := (BitVec.allOnes k).setWidth w
theorem masks64 (s r : BitVec 6) : DecodeBitMasks 1#1 s r false 64 σ = .ok ((lowOnes 64 (s.toNat + 1)).rotateRight r.toNat, lowOnes 64 ((s - r).toNat + 1)) σ := WP.eq (by
  sail_run [cb_hsb64]
  refine ⟨?_, rfl⟩; revert s r; decide +kernel)
theorem masks32 (s r : BitVec 6) (hs : s.extractLsb' 5 1 = 0#1) (hr : r.extractLsb' 5 1 = 0#1) :
    DecodeBitMasks 0#1 s r false 32 σ = .ok ((lowOnes 32 (s.toNat + 1)).rotateRight r.toNat, lowOnes 32 ((s - r).toNat % 32 + 1)) σ := WP.eq (by
  have a : (s &&& 31#6).toNat < 32 := by revert s; decide
  sail_run [cb_hsb32 s hs]
  refine ⟨?_, rfl⟩; clear a; revert s r; decide +kernel)

theorem cb_mask (k : Nat) (i : Nat) : (bitMask k).getLsbD i = (decide (i < 64) && decide (i < k)) := by
  simp only [bitMask, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
theorem cb_mask2 (k j : Nat) (i : Nat) : (BitVec.ofNat 64 ((2 ^ k - 1) * 2 ^ j)).getLsbD i = (decide (i < 64) && (decide (j ≤ i) && decide (i - j < k))) := by
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
theorem cb_rep (b : BitVec 1) (w i : Nat) : (BitVec.replicateBits b w).getLsbD i = (decide (i < w) && b.getLsbD 0) := by
  simp [BitVec.replicateBits, BitVec.getLsbD_replicate, Nat.mod_one]
theorem xBitfield (d n : BitVec 5) (sf : Bool) (op : Bfm) (r s' k : Nat) (hk : k = if r ≤ s' then s' - r else width sf + s' - r) :
    Body (execute_aarch64_instrs_integer_bitfield d.toNat (width sf) (op == .sbfm) (op != .bfm) n.toNat r s' (lowOnes _ (k + 1)) ((lowOnes _ (s' + 1)).rotateRight r)) []
      (.bitfield op sf d.toNat n.toNat r s') none := by
  intro s s1 e μ ops sym u L h1 h2
  cases sf <;> cases op <;> simp [A64.sem, ours, width] at h1 hk
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [width]; post_plain; ours_simp [hr.rd, hr.x]; refine hr.setX d.isLt ?_
    first | have rm : r % 32 = r := by omega | have rm : r % 64 = r := by omega
    clear B A F M L hs hr hm hpc htk hc ht k0 s0
    ext i hi
    split <;> simp only [tr, lowOnes, cb_mask, cb_mask2, cb_rep, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_signExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_rotateRight, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, BitVec.getLsbD_cast,
      BitVec.msb_eq_getLsbD_last, rm] <;>
      first | grind | (generalize BitVec.getLsbD (X σ d.toNat) = f; generalize BitVec.getLsbD (X σ n.toNat) = g; by_cases a1 : i ≤ k <;> by_cases a2 : i + r < 32 <;> by_cases a3 : i < 32 <;> by_cases a4 : i + r < 64 <;> grind (splits := 30))
theorem cb_diff64 : ∀ s r : BitVec 6, (s - r).toNat = if r.toNat ≤ s.toNat then s.toNat - r.toNat else 64 + s.toNat - r.toNat := by decide +kernel
theorem cb_diff32 : ∀ s r : BitVec 6, s.extractLsb' 5 1 = 0#1 → r.extractLsb' 5 1 = 0#1 →
    (s - r).toNat % 32 = if r.toNat ≤ s.toNat then s.toNat - r.toNat else 32 + s.toNat - r.toNat := by decide +kernel
theorem bitfield (Rd Rn : BitVec 5) (imms immr : BitVec 6) (N : BitVec 1) (opc : BitVec 2) (sf : BitVec 1)
    (ok : (opc != 3#2 && N == sf && (sf == 1#1 || (immr.extractLsb' 5 1 == 0#1 && imms.extractLsb' 5 1 == 0#1))) = true) :
    Body (decode_ubfm_aarch64_instrs_integer_bitfield Rd Rn imms immr N opc sf) [] (.bitfield (bfOp opc) (sf == 1#1) Rd.toNat Rn.toNat immr.toNat imms.toNat) none := by
  rcases bv1 sf with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp at ok
  iterate 3
    obtain ⟨rfl, a, b⟩ := ok
    refine .via (xBitfield _ _ _ _ _ _ _ (cb_diff32 imms immr b a)) fun σ c _ Q q => ?_
    sail_run [a, b] using [masks32 imms immr b a] until [execute_aarch64_instrs_integer_bitfield]; exact q
  all_goals
    subst ok
    refine .via (xBitfield _ _ _ _ _ _ _ (cb_diff64 imms immr)) fun σ c _ Q q => ?_
    sail_run using [masks64 imms immr] until [execute_aarch64_instrs_integer_bitfield]; exact q

end SailArm
