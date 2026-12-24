import SailArm.VdArith
import SailArm.LanesMul
import Isa.A64.Forms.Lanes
/-! # Vector comparisons, umax, umin, abs, cnt, not, mul, mla, mls -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

set_option hygiene false in
macro "nc_three " " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [A64.sem, vthree, v3el, v3narrow, Option.map_some, isFloat, saturates, vd_mapM, vd_flat, vwrite, Arr.bits, hb, ours, decide_true, Bool.and_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq, $ls,*] at h1
  obtain ⟨-, _, ⟨-, rfl⟩, rfl⟩ := h1))
set_option hygiene false in
macro "nc_start" : tactic => `(tactic| (
  open_body
  have hb := arr_bits hN hk
  have l : k ≤ 64 := by unfold isEsize at hk; omega))
set_option hygiene false in
macro "nc_run" : tactic => `(tactic| (
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run))

theorem nc_wide (x : BitVec k) (l : k ≤ 64) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) l))]
theorem nc_ltu (x y : BitVec k) (l : k ≤ 64) : Op.eval .ltu (x.setWidth 64) (y.setWidth 64) 0 = W.ofBool (x.toNat < y.toNat) := by simp only [Op.eval, nc_wide _ l]
theorem nc_lts (x y : BitVec k) (l : k ≤ 64) : Op.eval .lts (x.signExtend 64) (y.signExtend 64) 0 = W.ofBool (x.toInt < y.toInt) := by
  simp only [Op.eval, BitVec.toInt_signExtend_of_le l]
theorem nc_zero (b : Bool) : (W.ofBool b = 0#64) = (b = false) := by cases b <;> simp [W.ofBool]

theorem xCmp (d n m : BitVec 5) (eq uns : Bool) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd eq d.toNat N (N / k : Nat) k m.toNat n.toNat uns) []
      (.v3 (if uns then (if eq then .cmhs else .cmhi) else (if eq then .cmge else .cmgt)) ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  nc_start
  cases eq <;> cases uns <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> nc_three []
  all_goals
    nc_run
    vec_loop (fun v => v.2.2.1) []
    ours_simp [vd_getD, A64.maskOf, eval_trunc, hr.el (hk := hk), wide_narrow, nc_ltu, nc_lts, nc_zero, vd_mask]
    generalize BitVec.extractLsb' (e * k) k (V σ n.toNat) = x, BitVec.extractLsb' (e * k) k (V σ m.toNat) = y
    simp
theorem cmp (Rd Rn : BitVec 5) (eq : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2 || Q == 1#1) = true) :
    Body (decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd Rd Rn eq Rm size U Q) []
      (.v3 (if U == 1#1 then (if eq == 1#1 then .cmhs else .cmhi) else (if eq == 1#1 then .cmge else .cmgt)) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xCmp _ _ _ _ _ _ _ (qBits_cases Q) (vd_esize size)) fun σ c _ K q => ?_
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd

theorem nc_eqz (x : BitVec k) (l : k ≤ 64) : Op.eval .eqz (x.setWidth 64) 0 0 = W.ofBool (x.toInt == 0) := by
  apply ofBool_congr; simp [vd_wide_zero _ l, ← BitVec.toInt_inj]
theorem xCmeq0 (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd .CompareOp_EQ d.toNat N (N / k : Nat) k n.toNat) [] (.vunary .cmeq0 false ⟨k, N / k⟩ d.toNat n.toNat) none := by
  nc_start
  simp [A64.sem, vunary, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  nc_run
  vec_loop (fun v => v.2.1) []
  ours_simp [A64.maskOf, eval_trunc, hr.el (hk := hk), nc_eqz, vd_mask, beq_iff_eq]
theorem cmeq0 (Rd Rn : BitVec 5) (op : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) (ok' : ((size != 3#2 || Q == 1#1) && op == 1#1 && U == 0#1) = true) :
    Body (decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd Rd Rn op size U Q) []
      (.vunary .cmeq0 false ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat) none := by
  refine .via (xCmeq0 _ _ _ _ (qBits_cases Q) (vd_esize size)) fun σ c _ K q => ?_
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ok'
  obtain ⟨⟨ok, rfl⟩, rfl⟩ := ok'
  vd_decode execute_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd

theorem nc_max (x y : BitVec k) (l : k ≤ 64) : (if W.ofBool (x.toNat < y.toNat) = 0 then x.setWidth 64 else y.setWidth 64).setWidth k = BitVec.ofInt k (max (x.toNat : Int) y.toNat) := by
  by_cases h : x.toNat < y.toNat
  · rw [Int.max_eq_right (by omega)]; simp [h, W.ofBool, l]
  · rw [Int.max_eq_left (by omega)]; simp [h, W.ofBool, l]
theorem nc_min (x y : BitVec k) (l : k ≤ 64) : (if W.ofBool (x.toNat < y.toNat) = 0 then y.setWidth 64 else x.setWidth 64).setWidth k = BitVec.ofInt k (min (x.toNat : Int) y.toNat) := by
  by_cases h : x.toNat < y.toNat
  · rw [Int.min_eq_left (by omega)]; simp [h, W.ofBool, l]
  · rw [Int.min_eq_right (by omega)]; simp [h, W.ofBool, l]
theorem xUmax (d n m : BitVec 5) (mn : Bool) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (hw : ¬ 32 < k) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single d.toNat N (N / k : Nat) k m.toNat mn n.toNat true) []
      (.v3 (if mn then .umin else .umax) ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  nc_start
  cases mn <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> nc_three [hw]
  all_goals
    nc_run
    vec_loop (fun v => v.2.2.2) []
    ours_simp [vd_getD, hr.el (hk := hk), nc_ltu, nc_max, nc_min]
theorem nc_small : ∀ size : BitVec 2, (size != 3#2) = true → ¬ 32 < vdSize size := by decide
theorem umax (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok' : (size != 3#2 && U == 1#1) = true) :
    Body (decode_umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single Rd Rn o1 Rm size U Q) []
      (.v3 (if o1 == 1#1 then .umin else .umax) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  rw [Bool.and_eq_true, beq_iff_eq] at ok'
  obtain ⟨ok, rfl⟩ := ok'
  refine .via (xUmax _ _ _ _ _ _ (qBits_cases Q) (vd_esize size) (nc_small size ok)) fun σ c _ K q => ?_
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single

theorem nc_abs (x : BitVec k) (l : k ≤ 64) (k0 : 0 < k) :
    (if ((x.setWidth 64).extractLsb' (k - 1) 1).setWidth 64 = 0 then x.setWidth 64 else 0 - x.setWidth 64).setWidth k = BitVec.ofInt k (x.toInt.natAbs : Int) := by
  have e : (((x.setWidth 64).extractLsb' (k - 1) 1).setWidth 64 = 0) = (x.msb = false) := by
    rw [BitVec.msb_eq_getLsbD_last, show (x.setWidth 64).extractLsb' (k - 1) 1 = BitVec.ofBool (x.getLsbD (k - 1)) by
      ext i hi; simp [← BitVec.getLsbD_eq_getElem, show i = 0 by omega, show k - 1 < 64 by omega]]
    cases x.getLsbD (k - 1) <;> simp
  simp only [e]; split
  · rename_i h
    rw [wide_narrow _ l, Int.natAbs_of_nonneg (BitVec.toInt_nonneg_of_msb_false h), BitVec.ofInt_toInt]
  · rename_i h
    have := BitVec.toInt_neg_of_msb_true (Bool.not_eq_false _ ▸ h)
    rw [narrow_sub _ _ l, wide_narrow _ l, show ((x.toInt.natAbs : Nat) : Int) = -x.toInt by omega, BitVec.ofInt_neg, BitVec.ofInt_toInt]; simp
theorem xAbs (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd d.toNat N (N / k : Nat) k n.toNat false) [] (.vunary .abs false ⟨k, N / k⟩ d.toNat n.toNat) none := by
  nc_start
  simp [A64.sem, vunary, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  nc_run
  vec_loop Prod.snd []
  ours_simp [hr.el (hk := hk)]
  exact (nc_abs _ l k0).symm
theorem vAbs (Rd Rn : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok' : (U == 0#1 && (size != 3#2 || Q == 1#1)) = true) :
    Body (decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd Rd Rn size U Q) [] (.vunary .abs false ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat) none := by
  refine .via (xAbs _ _ _ _ (qBits_cases Q) (vd_esize size)) fun σ c _ K q => ?_
  rw [Bool.and_eq_true, beq_iff_eq] at ok'
  obtain ⟨rfl, ok⟩ := ok'
  vd_decode execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd

theorem nc_cnt : ∀ x : BitVec 8, (Op.eval .popcnt (x.setWidth 64) 0 0).setWidth 8 = BitVec.ofInt 8 (BitCount x) := by decide +kernel
theorem xCnt (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (h8 : k = 8) :
    Body (execute_aarch64_instrs_vector_arithmetic_unary_cnt d.toNat N (N / k) k n.toNat) [] (.vunary .cnt false ⟨k, N / k⟩ d.toNat n.toNat) none := by
  nc_start
  simp [A64.sem, vunary, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  nc_run
  vec_loop Prod.snd []
  ours_simp [hr.el (hk := hk)]
  subst h8; exact (nc_cnt _).symm
theorem vCnt (Rd Rn : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (ok : (size == 0#2) = true) :
    Body (decode_cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt Rd Rn size Q) [] (.vunary .cnt false ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat) none := by
  refine .via (xCnt _ _ _ _ (qBits_cases Q) (.inl rfl) rfl) fun σ c _ K q => ?_
  cases eq_of_beq ok
  rcases bv1 Q with rfl | rfl <;> sail_run until [execute_aarch64_instrs_vector_arithmetic_unary_cnt] <;> exact q

theorem nc_not (x : BitVec k) (l : k ≤ 64) : (~~~(x.setWidth 64)).setWidth k = ~~~x := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega]
theorem xNot (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_unary_not d.toNat N (N / k) k n.toNat) [] (.vunary .not false ⟨k, N / k⟩ d.toNat n.toNat) none := by
  nc_start
  simp [A64.sem, vunary, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  nc_run
  vec_loop Prod.snd []
  ours_simp [hr.el (hk := hk), nc_not]
theorem vNot (Rd Rn : BitVec 5) (Q : BitVec 1) (_ : true = true) :
    Body (decode_not_advsimd_aarch64_instrs_vector_arithmetic_unary_not Rd Rn Q) [] (.vunary .not false ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat) none := by
  refine .via (xNot _ _ _ _ (qBits_cases Q) (.inl rfl)) fun σ c _ K q => ?_
  rcases bv1 Q with rfl | rfl <;> sail_run until [execute_aarch64_instrs_vector_arithmetic_unary_not] <;> exact q

theorem xMul (d n m : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (hw : (k == 64) = false) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product d.toNat N (N / k : Nat) k m.toNat n.toNat false) []
      (.v3 .mul ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  nc_start
  nc_three [hw]
  nc_run
  vec_loop (fun v => v.2.2.2) []
  ours_simp [vd_getD, hr.el (hk := hk), op_mul, narrow_mul, wide_narrow, ofInt_mul_nat]
theorem nc_not64 : ∀ size : BitVec 2, (size != 3#2) = true → (vdSize size == 64) = false := by decide
theorem vMul (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok' : (size != 3#2 && U == 0#1) = true) :
    Body (decode_mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product Rd Rn Rm size U Q) []
      (.v3 .mul ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  rw [Bool.and_eq_true, beq_iff_eq] at ok'
  obtain ⟨ok, rfl⟩ := ok'
  refine .via (xMul _ _ _ _ _ (qBits_cases Q) (vd_esize size) (nc_not64 size ok)) fun σ c _ K q => ?_
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product
theorem xMla (d n m : BitVec 5) (sub : Bool) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (hw : (k == 64) = false) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum d.toNat N (N / k : Nat) k m.toNat n.toNat sub) []
      (.v3 (if sub then .mls else .mla) ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  nc_start
  cases sub <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> nc_three [hw]
  all_goals
    nc_run
    vec_loop (fun v => v.2.2.2) []
    ours_simp [vd_getD, hr.el (hk := hk), op_mul, narrow_mul, narrow_add, narrow_sub, wide_narrow, ofInt_mul_nat]
theorem vMla (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2) = true) :
    Body (decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum Rd Rn Rm size U Q) []
      (.v3 (if U == 1#1 then .mls else .mla) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xMla _ _ _ _ _ _ (qBits_cases Q) (vd_esize size) (nc_not64 size ok)) fun σ c _ K q => ?_
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum

end SailArm
