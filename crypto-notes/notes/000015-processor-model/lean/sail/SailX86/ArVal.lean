import SailX86.ArBase
import SailX86.ArSat
/-! # Values of elements: comparisons, saturation, sign, products -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem ar_sext1 (n : Nat) : (1#1).signExtend n = BitVec.allOnes n ∧ (0#1).signExtend n = 0#n := by
  constructor <;> ext i hi <;> simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, hi]
theorem ar_cmpeq (x y : W) : 0#64 - Op.eval .eqz (x ^^^ y) 0 0 = cmp_eq x y := by
  simp only [cmp_eq, is_eq, is_zero, ar_nonzero _ (show 64 ≤ 512 by omega), Op.eval, W.ofBool, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length]
  by_cases h : x ^^^ y = 0#64 <;> simp [h] <;> rfl
theorem ar_cmpeq_same (x : W) : BitVec.allOnes 64 = cmp_eq x x := by rw [← ar_cmpeq]; simp [Op.eval, W.ofBool]
theorem ar_cmpgt (x y : BitVec 16) : (0#64 - Op.eval .lts (y.signExtend 64) (x.signExtend 64) 0).setWidth 16 = cmp_gt x y := by
  have e : is_gt x y = if y.toInt < x.toInt then 1#1 else 0#1 := by
    simp only [is_gt, access_eq, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length, bit_ite]
    have := x.isLt; have := y.isLt
    show (if (y.signExtend 17 - x.signExtend 17).toNat / 2 ^ 16 % 2 = 1 then _ else _) = _
    simp only [BitVec.toNat_sub, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    congr 1; apply propext; split <;> split <;> split <;> split <;> simp at * <;> omega
  simp only [cmp_gt, e, Op.eval, W.ofBool, BitVec.toInt_signExtend_of_le (show 16 ≤ 64 by omega)]
  by_cases c : y.toInt < x.toInt <;> simp only [c, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] <;> simp only [sign_extend, Sail.BitVec.signExtend, ar_sext1, Sail.BitVec.length] <;> decide
theorem ar_cmpgt_same (x : BitVec 16) : 0#16 = cmp_gt x x := by rw [← ar_cmpgt]; simp [Op.eval, W.ofBool]
theorem ar_sign (x y : BitVec 32) : (if y.setWidth 64 = 0 then 0 else if (y.extractLsb' 31 1).setWidth 64 = 0 then x.setWidth 64 else 0 - x.setWidth 64).setWidth 32 = psign x y := by
  have z : (y.setWidth 64 = 0) = (y = 0#32) := by rw [← BitVec.toNat_inj, ← BitVec.toNat_inj]; have := y.isLt; simp; omega
  simp only [psign, ar_nonzero _ (show 32 ≤ 512 by omega), access_eq, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length, z]
  show _ = ((x ^^^ (y.extractLsb' 31 1).signExtend 32) - (y.extractLsb' 31 1).signExtend 32) &&& _
  by_cases h : y = 0#32
  · simp [h, ar_sext1]
  · rcases bv1 (y.extractLsb' 31 1) with e | e <;> simp only [h, e, if_false, ar_sext1, BitVec.and_allOnes]
    · simp
    · rw [if_neg (by decide), show (0 : W) = (0#32).setWidth 64 from rfl, ar_sub _ _ (by omega), BitVec.xor_allOnes, BitVec.zero_sub, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]; rfl
theorem ar_slice0 (i : Int) : get_slice_int 64 i 0 = BitVec.ofInt 64 i := by
  ext j hj; simp only [get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]; exact getLsbD_ofInt _ hj (by omega)
theorem ar_muludq (x y : W) (σ) : packed_elem_op .PB_Pmuludq x y σ = .ok (Op.eval .mul32u x y 0) σ := WP.eq (by
  sail_run; refine ⟨?_, rfl⟩
  simp only [to_bits, ar_slice0, Op.eval, ← Int.natCast_mul, Int.toNat_natCast, BitVec.ofInt_natCast]; simp)
theorem ar_muldq (x y : W) (σ) : packed_elem_op .PB_Pmuldq x y σ = .ok (Op.eval .mul32s x y 0) σ := WP.eq (by
  sail_run; refine ⟨?_, rfl⟩
  simp only [to_bits_truncate, ar_slice0, Op.eval, W.sval, BitVec.toInt_eq_toNat_bmod, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have b (a : Nat) : (if 2 * (a % 2 ^ 32) < 2 ^ 32 then ((a % 2 ^ 32 : Nat) : Int) else (a % 2 ^ 32 : Nat) - (2 ^ 32 : Nat)) = Int.bmod (a % 2 ^ 32 : Nat) (2 ^ 32) := by
    simp only [Int.bmod]; split <;> split <;> omega
  rw [b, b])
theorem ar_e1 (x y : W) (σ) : packed_elem_op .PB_CmpEq x y σ = .ok (cmp_eq x y) σ := WP.eq (by sail_run; sail_rfl)
theorem ar_e2 (x y : BitVec 16) (σ) : packed_elem_op .PB_CmpGt x y σ = .ok (cmp_gt x y) σ := WP.eq (by sail_run; sail_rfl)
theorem ar_e3 (x y : BitVec 8) (σ) : packed_elem_op .PB_SatAddU x y σ = .ok (sat_add_u x y) σ := WP.eq (by sail_run; sail_rfl)
theorem ar_e4 (x y : BitVec 32) (σ) : packed_elem_op .PB_PSign x y σ = .ok (psign x y) σ := WP.eq (by sail_run; sail_rfl)
set_option hygiene false in
macro "val_elems " a:term:max b:term:max : tactic => `(tactic| (
  try simp only [Operand.v.injEq, and_true, reduceCtorEq, if_false]
  try simp only [Vec.zero, Vec.ones, Vec.mask, Vec.eq, Vec.lt, if_true, eval_ite]
  elems [hr]
  all_goals first | exact $a _ _ | rfl | (split; (subst_vars; exact $b _); exact $a _ _)))

end SailX86
