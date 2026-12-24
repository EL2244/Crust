import SailX86.Ops
/-! # Flags -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem bit (x : BitVec n) (k : Nat) : (x.extractLsb' k 1).setWidth 64 = W.ofBool (x.getLsbD k) := by
  ext i hi; cases h : x.getLsbD k <;> by_cases e : i = 0 <;> simp [W.ofBool, ← BitVec.getLsbD_eq_getElem, e, h, BitVec.getLsbD_one] <;> omega
theorem bit_toNat (x : BitVec n) (k : Nat) : ((x.extractLsb' k 1).setWidth 64).toNat = x.toNat / 2 ^ k % 2 := by simp [Nat.shiftRight_eq_div_pow]; omega
theorem wide65 (a : W) : (0#1 ++ a).toNat = a.toNat := by rw [BitVec.toNat_append]; simp
theorem zf_eq (r : W) : Op.eval .eqz r 0 0 = ((@HSub.hSub (BitVec 65) _ _ _ (0#1 ++ r) 1#65).extractLsb' 64 1).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; rw [bit_toNat, BitVec.toNat_sub, wide65]; have := r.isLt
  by_cases h : r = 0#64 <;> simp [Op.eval, W.ofBool, h]
  have : r.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e); omega
theorem cf_adc (a b : W) (c : BitVec 1) : Op.eval (.carry 64) a b (c.setWidth 64) = ((@HAdd.hAdd (BitVec 65) (BitVec 65) _ _ (@HAdd.hAdd (BitVec 65) (BitVec 65) _ _ (0#1 ++ a) (0#1 ++ b)) (c.setWidth 65)).extractLsb' 64 1).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; rw [bit_toNat, BitVec.toNat_add, BitVec.toNat_add, wide65, wide65]; have := a.isLt; have := b.isLt; have := c.isLt
  simp only [Op.eval, W.ofBool, BitVec.toNat_setWidth]; split <;> simp at * <;> omega
theorem cf_sbb (a b : W) (c : BitVec 1) : Op.eval (.borrow 64) a b (c.setWidth 64) = ((@HSub.hSub (BitVec 65) (BitVec 65) _ _ (@HSub.hSub (BitVec 65) (BitVec 65) _ _ (0#1 ++ a) (0#1 ++ b)) (c.setWidth 65)).extractLsb' 64 1).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; rw [bit_toNat, BitVec.toNat_sub, BitVec.toNat_sub, wide65, wide65]; have := a.isLt; have := b.isLt; have := c.isLt
  simp only [Op.eval, W.ofBool, BitVec.toNat_setWidth]; split <;> simp at * <;> omega
theorem cf_add (a b : W) : Op.eval (.carry 64) a b 0#64 = ((@HAdd.hAdd (BitVec 65) (BitVec 65) _ _ (0#1 ++ a) (0#1 ++ b)).extractLsb' 64 1).setWidth 64 := by simpa using cf_adc a b 0#1
theorem cf_sub (a b : W) : Op.eval (.borrow 64) a b 0#64 = ((@HSub.hSub (BitVec 65) (BitVec 65) _ _ (0#1 ++ a) (0#1 ++ b)).extractLsb' 64 1).setWidth 64 := by simpa using cf_sbb a b 0#1
theorem bit_ite (x : BitVec n) (k : Nat) : x.extractLsb' k 1 = if x.toNat / 2 ^ k % 2 = 1 then 1#1 else 0#1 := by
  apply BitVec.eq_of_toNat_eq; split <;> simp [Nat.shiftRight_eq_div_pow] <;> omega
theorem sval64 (x : W) : W.sval x 64 = if x.toNat / 2 ^ 63 % 2 = 1 then (x.toNat : Int) - 18446744073709551616 else (x.toNat : Int) := by
  have := x.isLt; simp only [W.sval, Int.bmod]; split <;> split <;> simp at * <;> omega
theorem sx65 (x : W) : (x.signExtend 65).toNat = x.toNat + if x.toNat / 2 ^ 63 % 2 = 1 then 2 ^ 64 else 0 := by
  have := x.isLt; rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]; split <;> split <;> simp at * <;> omega
macro "of_tac" : tactic => `(tactic| (
  simp only [Op.eval, W.ofBool, sval64, bit_ite, sx65, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  repeat' split
  all_goals first | rfl | (exfalso; simp at *; omega)))
theorem of_add (a b : W) : Op.eval (.ovfAdd 64) a b 0#64 = (~~~(a.extractLsb' 63 1 ^^^ b.extractLsb' 63 1) &&& ((a + b).extractLsb' 63 1 ^^^ a.extractLsb' 63 1)).setWidth 64 := by
  have := a.isLt; have := b.isLt; of_tac
theorem of_sub (a b : W) : Op.eval (.ovfSub 64) a b 0#64 = ((a.extractLsb' 63 1 ^^^ b.extractLsb' 63 1) &&& ((a - b).extractLsb' 63 1 ^^^ a.extractLsb' 63 1)).setWidth 64 := by
  have := a.isLt; have := b.isLt; of_tac
theorem of_adc (a b : W) (c : BitVec 1) : Op.eval (.ovfAdd 64) a b (c.setWidth 64) =
    ((a.signExtend 65 + b.signExtend 65 + c.setWidth 65).extractLsb' 64 1 ^^^ (a.signExtend 65 + b.signExtend 65 + c.setWidth 65).extractLsb' 63 1).setWidth 64 := by
  have := a.isLt; have := b.isLt; have := c.isLt; of_tac
theorem of_sbb (a b : W) (c : BitVec 1) : Op.eval (.ovfSub 64) a b (c.setWidth 64) =
    ((a.signExtend 65 - b.signExtend 65 - c.setWidth 65).extractLsb' 64 1 ^^^ (a.signExtend 65 - b.signExtend 65 - c.setWidth 65).extractLsb' 63 1).setWidth 64 := by
  have := a.isLt; have := b.isLt; have := c.isLt; of_tac
theorem adc_eq (a b : W) (c : BitVec 1) : Op.eval .adc a b (c.setWidth 64) = a + b + c.setWidth 64 ∧ Op.eval .sbb a b (c.setWidth 64) = a - b - c.setWidth 64 := by
  rcases bv1 c with rfl | rfl <;> exact ⟨rfl, rfl⟩
theorem upd_ite : upd reg d v n = if d = n then v else reg n := by unfold upd; simp only [eq_comm]
set_option hygiene false in
/-- Regs, location by location; equations between values are left -/
macro "regs_fields" : tactic => `(tactic| (
  refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, fun n hn => ?_, fun n hn l hl => ?_⟩ <;>
  (try simp (disch := first | omega | exact reg4_lt _ _ | loc_omega) only [upd_ne, upd_same, G_setG, getSet, getSetG, getSetZ, getSetK, set_G, set_Z, set_K, G_setZ, G_setK, Z_setG, Z_setK, K_setG, K_setZ]) <;>
  first | exact hr.g _ hn | exact hr.cf | exact hr.zf | exact hr.sf | exact hr.of | exact hr.mxcsr | exact hr.k _ hn | exact hr.z _ hn _ hl | rfl | (rw [upd_ite, hr.g _ hn]; done) | skip))

end SailX86
