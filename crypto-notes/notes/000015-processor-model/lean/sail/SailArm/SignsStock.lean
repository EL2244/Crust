import SailArm.WitnessPac
/-! # Signs holds for all addresses of 48 bits with the top byte ignored, with and without PAuth2 and FPAC -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

structure Stock (p2 fp : Bool) (σ : St) : Prop where
  feat : ∀ f, feat σ f = (f == .FEAT_AA64EL0 || f == .FEAT_PAuth || f == .FEAT_PACQARMA5 || f == .FEAT_BTI || p2 && f == .FEAT_PAuth2 || fp && f == .FEAT_FPAC)
  sctlr : get σ SCTLR_EL1 = 0x80001005#64
  tcr : get σ TCR_EL1 = 0x2580100010#64
  hcr : get σ HCR_EL2 = 0x20080000000#64
  scr : get σ SCR_EL3 = 0x20401#64
  pa : get σ __supported_pa_size = (48 : Int)
  rc : get σ RC = rc
theorem Stock.same (b : Stock p2 fp σ) (s : Same T σ τ) : Stock p2 fp τ := by
  have e := s.regs
  have a : SailArm.feat τ = SailArm.feat σ := by funext f; simp only [SailArm.feat, e FeatureImpl (by decide +kernel)]
  cases b; constructor <;> simp (disch := decide +kernel) only [a, e] <;> assumption
theorem Stock.host (b : Stock p2 fp σ) : inHost σ = false := by simp only [inHost, b.feat]; cases p2 <;> cases fp <;> rfl
def sign' (c : W) (r : BitVec 48) : W := ((0#8 ++ 0#1) ++ c.extractLsb' 48 7) ++ r
theorem sign'_bit (c : W) (r i) : (sign' c r).getLsbD i = if i < 48 then r.getLsbD i else if i < 55 then c.getLsbD i else false := by
  unfold sign'; rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_extractLsb']
  split; · rfl
  split; · rw [if_pos (by omega), show 48 + (i - 48) = i by omega]; simp [*]
  rw [if_neg (show ¬ i < 55 by omega)]; simp
theorem s55 (c r) : (sign' c r).extractLsb' 55 1 = 0#1 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign'_bit, show i = 0 by omega]
theorem sLow (c r) : (sign' c r).extractLsb' 0 48 = r := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign'_bit, hi]
theorem sMid (c r) : (sign' c r).extractLsb' 48 7 = c.extractLsb' 48 7 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign'_bit, hi, show 48 + i < 55 by omega]
theorem sTop (c r) : (sign' c r).extractLsb' 56 8 = 0#8 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign'_bit, show ¬ 56 + i < 48 by omega, show ¬ 56 + i < 55 by omega]
theorem zMid : (0#64).extractLsb' 48 7 = 0#7 := rfl
theorem e0 (r : BitVec 48) : (0#16 ++ r : W) = sign' 0#64 r := by
  ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, sign'_bit, BitVec.getLsbD_append]; simp
theorem masked (r) : sign' 0#64 r &&& 18410433801713876992#64 = 0#64 := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, sign'_bit]; split
  · rw [(by decide : ∀ i < 48, (18410433801713876992#64).getLsbD i = false) i ‹_›]; simp
  · simp
theorem cleared (c r) : BitVec.updateSubrange' (sign' c r) 48 7 0#7 = sign' 0#64 r := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, sign'_bit, BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  rw [(by decide : ∀ i < 64, (BitVec.zeroExtend 64 (BitVec.allOnes 7) <<< 48).getLsbD i = decide (48 ≤ i ∧ i < 55)) i hi, show BitVec.zeroExtend 64 0#7 <<< 48 = 0#64 from rfl]
  by_cases a : i < 48
  · simp [a, hi, show ¬ 48 ≤ i by omega]
  · by_cases b : i < 55 <;> simp [a, b, show 48 ≤ i by omega]
theorem tbi1 (b : Stock p2 fp σ) (c : Cfg σ) (h : x.extractLsb' 55 1 = 0#1) : EffectiveTBI x true 0#2 σ = .ok 1#1 σ := WP.eq (by
  unfold EffectiveTBI; cases p2 <;> cases fp <;> sail_run [b.feat, Bool.and_false, b.tcr, b.hcr, b.scr, b.host, c.el, h] <;> sail_rfl)
theorem mtx0' (b : Stock p2 fp σ) (c : Cfg σ) : EffectiveMTX x true 0#2 σ = .ok 0#1 σ := WP.eq (by
  unfold EffectiveMTX; cases p2 <;> cases fp <;> sail_run! [b.feat, Bool.and_false, b.tcr, b.hcr, b.scr, b.host, c.el] <;> sail_rfl)
theorem stock_signs (b : Stock p2 fp σ) (r : BitVec 48) (sp : W) : Signs T σ (sign' 0#64 r) sp (sign' (qarma (sign' 0#64 r) sp (get σ APIAKeyHi_EL1) (get σ APIAKeyLo_EL1)) r) := by
  have hi (x y : W) : (x ++ y).extractLsb' 64 64 = x := by ext i h; rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]; simp [h]
  have lo (x y : W) : (x ++ y).extractLsb' 0 64 = y := by ext i h; rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]; simp [h]
  refine ⟨by rw [b.feat]; cases p2 <;> cases fp <;> rfl, fun τ s c => ?_, fun τ s c => ?_⟩
  all_goals
    have b := b.same s
    have q d m k k' := runQarma (d := d) (m := m) (k := k) (k' := k') c.toTotal b.rc
    have t x := tbi1 (x := x) b c
    have t' x := mtx0' (x := x) b c
    rw [← s.regs APIAKeyHi_EL1 (by decide +kernel), ← s.regs APIAKeyLo_EL1 (by decide +kernel)]
    refine WP.eq ?_
    cases p2 <;> cases fp <;> sail_run [b.feat, Bool.and_false, b.sctlr, b.tcr, b.hcr, b.scr, b.pa, b.host, c.el, s55, sLow, sMid, sTop, zMid, hi, lo, e0, masked, cleared, BitVec.xor_self, BitVec.zero_xor] using [q, t, t'] <;> sail_rfl

end SailArm
