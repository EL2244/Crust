import SailArm.WitnessPac
/-! # The state signs the address 2^20 -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def sign (c : W) : W := ((c.extractLsb' 56 8 ++ 0#1) ++ c.extractLsb' 25 30) ++ 0x100000#25
theorem sign_bit (c : W) (i) : (sign c).getLsbD i = if i < 25 then (0x100000#25).getLsbD i else if i = 55 then false else c.getLsbD i := by
  unfold sign; rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_extractLsb']
  split; · rfl
  split; · rw [if_neg (by omega), show 25 + (i - 25) = i by omega]; simp [*]
  split; · rw [if_pos (by omega)]; simp
  rw [if_neg (by omega), show 56 + (i - 25 - 30 - 1) = i by omega]
  by_cases h : i < 64
  · simp [show i - 25 - 30 - 1 < 8 by omega]
  · simp [BitVec.getLsbD_of_ge c i (by omega)]
theorem sign_55 (c : W) : (sign c).extractLsb' 55 1 = 0#1 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign_bit, show i = 0 by omega]
theorem sign_low (c : W) : (sign c).extractLsb' 0 25 = 0x100000#25 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign_bit, hi]
theorem sign_mid (c : W) : (sign c).extractLsb' 25 30 = c.extractLsb' 25 30 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign_bit, hi, show 25 + i ≠ 55 by omega]
theorem sign_top (c : W) : (sign c).extractLsb' 56 8 = c.extractLsb' 56 8 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, sign_bit, hi, show ¬ 56 + i < 25 by omega, show 56 + i ≠ 55 by omega]
theorem tbi0 (b : Boot w true σ) (c : Cfg σ) (h : x.extractLsb' 55 1 = 0#1) : EffectiveTBI x true 0#2 σ = .ok 0#1 σ := WP.eq (by
  unfold EffectiveTBI; cases w <;> sail_run [b.feat, Bool.and_false, b.tcr, b.hcr, b.scr, inHost_boot b, c.el, h] <;> sail_rfl)
theorem mtx0 (b : Boot w true σ) (c : Cfg σ) : EffectiveMTX x true 0#2 σ = .ok 0#1 σ := WP.eq (by
  unfold EffectiveMTX; cases w <;> sail_run! [b.feat, Bool.and_false, b.tcr, b.hcr, b.scr, inHost_boot b, c.el] <;> sail_rfl)
theorem signs (b : Boot w true σ) (sp : W) : Signs T σ 0x100000#64 sp (sign (qarma 0x100000#64 sp 1#64 2#64)) := by
  refine ⟨by rw [b.feat]; cases w <;> rfl, fun τ s c => ?_, fun τ s c => ?_⟩
  all_goals
    have b := b.same s
    have q d m k k' := runQarma (d := d) (m := m) (k := k) (k' := k') c.toTotal b.rc
    have t x := tbi0 (x := x) b c
    have t' x := mtx0 (x := x) b c
    refine WP.eq ?_
    cases w <;> sail_run [b.feat, Bool.and_false, b.sctlr, b.tcr, b.hcr, b.scr, b.pa, b.ttbr, b.mair, b.hi, b.lo, inHost_boot b, c.el, sign_55, sign_low, sign_mid, sign_top] using [q, t, t'] <;> sail_rfl

end SailArm
