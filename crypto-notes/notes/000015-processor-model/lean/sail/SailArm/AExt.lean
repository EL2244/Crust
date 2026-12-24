import SailArm.Mem
/-! # Extended registers -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 1000000

/-! ## Extended registers -/

def aExt : ExtendType → A64.Extend
  | .ExtendType_UXTB => .uxtb | .ExtendType_UXTH => .uxth | .ExtendType_UXTW => .uxtw | .ExtendType_UXTX => .uxtx
  | .ExtendType_SXTB => .sxtb | .ExtendType_SXTH => .sxth | .ExtendType_SXTW => .sxtw | .ExtendType_SXTX => .sxtx
def aExtTy (x : BitVec 3) : ExtendType :=
  if x = 0 then .ExtendType_UXTB else if x = 1 then .ExtendType_UXTH else if x = 2 then .ExtendType_UXTW else if x = 3 then .ExtendType_UXTX
  else if x = 4 then .ExtendType_SXTB else if x = 5 then .ExtendType_SXTH else if x = 6 then .ExtendType_SXTW else .ExtendType_SXTX
theorem a_decodeExt : DecodeRegExtend x σ = .ok (aExtTy x) σ := WP.eq (by
  rcases bv3 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> sail_run <;> sail_rfl)
def aExtV (ty : ExtendType) (x : W) : W := match ty with
  | .ExtendType_UXTB => (x.setWidth 8).setWidth 64 | .ExtendType_UXTH => (x.setWidth 16).setWidth 64 | .ExtendType_UXTW => (x.setWidth 32).setWidth 64 | .ExtendType_UXTX => x
  | .ExtendType_SXTB => (x.setWidth 8).signExtend 64 | .ExtendType_SXTH => (x.setWidth 16).signExtend 64 | .ExtendType_SXTW => (x.setWidth 32).signExtend 64 | .ExtendType_SXTX => x
theorem a_app (y : BitVec a) (k i : Nat) : @BitVec.getLsbD (no_index (a + k)) (@HAppend.hAppend _ _ (no_index (BitVec (a + k))) _ y 0#k) i = (decide (k ≤ i) && y.getLsbD (i - k)) := by
  rw [BitVec.getLsbD_append]; split <;> simp <;> omega
theorem a_extendReg {ty : ExtendType} {m k : Nat} (h : Total σ) (hm : m < 32) (hw : w = 32 ∨ w = 64) (hk : k ≤ 4) :
    ExtendReg m ty k w σ = .ok ((aExtV ty (X σ m) <<< k).setWidth w) σ := WP.eq (by
  rcases hw with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> cases ty <;> sail_run <;> refine ⟨?_, rfl⟩ <;>
    generalize X σ m = x <;> ext i hi <;>
    simp only [aExtV, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, a_app, BitVec.getLsbD_extractLsb',
      BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_zero] <;> clear h hm hk <;> grind)
theorem a_evalExt {ty : ExtendType} {m : Nat} (R : Regs reg σ) (hm : m < 32) :
    (A64.ext (aExt ty) (rdE (match aExt ty with | .uxtx | .sxtx => 64 | _ => 32) m)).eval sym nx reg ld = aExtV ty (X σ m) := by
  cases ty <;> simp (disch := omega) only [aExt, A64.ext, aExtV, ours, R.rd, tr_eq, slice_zero, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]

end SailArm
