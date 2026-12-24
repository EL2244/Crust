import SailArm.Asl
/-! # Products, extr, shifts by a register -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

theorem cm_narrow_mul (x y : W) (h : w ≤ 64) : (x * y).setWidth w = x.setWidth w * y.setWidth w := BitVec.setWidth_mul _ _ h
theorem cm_ofInt_sub (a b : Int) : BitVec.ofInt w (a - b) = BitVec.ofInt w a - BitVec.ofInt w b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem cm_ofInt_toNat (x : BitVec w) : BitVec.ofInt w (x.toNat : Int) = x := by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem xMadd (d n m a : BitVec 5) (sf sub : Bool) :
    Body (execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub a.toNat d.toNat (width sf) (width sf) m.toNat n.toNat sub) []
      (.madd sub sf d.toNat n.toNat m.toNat a.toNat) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  simp [ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  cases sub <;> sail_run <;> post_plain <;> ours_simp [hr.rd] <;> refine hr.setX d.isLt ?_ <;>
    simp (disch := omega) only [tr_eq, Op.eval, narrow_add, narrow_sub, cm_narrow_mul, wide_narrow, BitVec.ofInt_add, cm_ofInt_sub, BitVec.ofInt_mul, cm_ofInt_toNat]
theorem madd (Rd Rn Ra : BitVec 5) (o0 : BitVec 1) (Rm : BitVec 5) (sf : BitVec 1) (_ : true = true) :
    Body (decode_madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra o0 Rm sf) [] (.madd (o0 == 1#1) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat Ra.toNat) none := by
  refine .via (xMadd _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub] <;> exact q

theorem cm_sub63 (i : Int) : @Eq W (integer_subrange i 63 0) (BitVec.ofInt 64 i) := (BitVec.setWidth_eq _).symm.trans (subrange_low i 63 64 rfl)
theorem cm_low32 (x : W) : BitVec.toNat ((x.setWidth 32).setWidth 64) % 2 ^ 32 = (x.setWidth 32).toNat := by simp
theorem maddl (Rd Rn Ra : BitVec 5) (o0 : BitVec 1) (Rm : BitVec 5) (U : BitVec 1) (_ : true = true) :
    Body (decode_smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 Rd Rn Ra o0 Rm U) [] (.maddl (U == 0#1) (o0 == 1#1) Rd.toNat Rn.toNat Rm.toNat Ra.toNat) none := by
  open_body
  rcases bv1 U with rfl | rfl <;> rcases bv1 o0 with rfl | rfl <;> simp [A64.sem, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run; post_plain; ours_simp [hr.rd]; refine hr.setX Rd.isLt (.trans ?_ ((BitVec.setWidth_eq _).trans (cm_sub63 _)).symm)
    simp (disch := omega) only [tr_eq, Op.eval, cm_low32, sval_wide, BitVec.ofInt_add, cm_ofInt_sub, cm_ofInt_toNat, BitVec.ofInt_toInt, BitVec.setWidth_eq, ← Int.natCast_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem cm_high (p : Int) : (BitVec.ofInt 128 p).extractLsb' 64 64 = BitVec.ofInt 64 (p / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]; omega
theorem mulh (Rd Rn Ra Rm : BitVec 5) (U : BitVec 1) (_ : true = true) :
    Body (decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm U) [] (.mulh (U == 0#1) Rd.toNat Rn.toNat Rm.toNat) none := by
  open_body
  rcases bv1 U with rfl | rfl <;> simp [A64.sem, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run; post_plain; ours_simp [hr.rd]; refine hr.setX Rd.isLt (.trans ?_ ((subrange_eq _ 127 64 64 rfl (by decide)).trans (cm_high _)).symm)
    simp only [Op.eval]
    try (rw [← Int.natCast_mul, Nat.shiftRight_eq_div_pow, ← BitVec.ofInt_natCast]; rfl)

theorem xExtr (d n m : BitVec 5) (sf : Bool) (k : Nat) :
    Body (execute_aarch64_instrs_integer_ins_ext_extract_immediate d.toNat (width sf) k m.toNat n.toNat) [] (.extr sf d.toNat n.toNat m.toNat k) none := by
  open_body
  cases sf <;> simp [A64.sem, ours, width] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [width]; post_plain; ours_simp [hr.rd]; refine hr.setX d.isLt ?_
    ext i hi; split <;> simp [tr, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> grind
theorem extr (Rd Rn : BitVec 5) (imms : BitVec 6) (Rm : BitVec 5) (N sf : BitVec 1) (ok : (N == sf && (sf == 1#1 || imms.extractLsb' 5 1 == 0#1)) = true) :
    Body (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm N sf) [] (.extr (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat imms.toNat) none := by
  refine .via (xExtr _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> simp at ok <;> sail_run [ok] until [execute_aarch64_instrs_integer_ins_ext_extract_immediate] <;> exact q

theorem cm_count32 (x : W) : ((tr 32 x).extractLsb' 0 5).setWidth 64 = BitVec.ofNat 64 ((x.setWidth 32).toNat.mod 32) := by
  apply BitVec.eq_of_toNat_eq; show _ = (_ % 32) % _; simp [tr]
theorem cm_count64 (x : W) : (x.extractLsb' 0 6).setWidth 64 = BitVec.ofNat 64 (x.toNat.mod 64) := by
  apply BitVec.eq_of_toNat_eq; show _ = (_ % 64) % _; simp
theorem cm_rest (w k : Nat) (h : k ≤ w) (l : w ≤ 64) : BitVec.ofNat 64 w - BitVec.ofNat 64 k = BitVec.ofNat 64 (w - k) := by
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem xShiftv (d n m : BitVec 5) (sf : Bool) (ty : ShiftType) :
    Body (execute_aarch64_instrs_integer_shift_variable d.toNat (width sf) m.toNat n.toNat ty) [] (.shiftv (shOf ty) sf d.toNat n.toNat m.toNat) none := by
  open_body
  cases sf <;> cases ty <;> simp [A64.sem, ours, width, shOf] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [width]; post_plain; ours_simp [hr.rd]; refine hr.setX d.isLt ?_
    simp only [cm_count32, cm_count64]
    generalize hk : Nat.mod _ _ = k
    first | have hk' : k < 32 := hk ▸ Nat.mod_lt _ (by decide) | have hk' : k < 64 := hk ▸ Nat.mod_lt _ (by decide)
    simp (disch := omega) only [cm_rest, shl_nat, shr_nat, shv, tr, Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.min_eq_left, BitVec.setWidth_eq]
    try (ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_or, BitVec.getLsbD_rotateRight, BitVec.msb_signExtend, Nat.mod_eq_of_lt hk', BitVec.msb_eq_getLsbD_last]; grind)
theorem shiftv (Rd Rn : BitVec 5) (op2 : BitVec 2) (Rm : BitVec 5) (sf : BitVec 1) (_ : true = true) :
    Body (decode_lslv_aarch64_instrs_integer_shift_variable Rd Rn op2 Rm sf) [] (.shiftv (shiftOf op2) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat) none := by
  simp only [shiftOf_eq] at *
  refine .via (xShiftv _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_shift_variable] <;> exact q

end SailArm
