import SailArm.VShift
/-! # Vector add, sub, cmtst, cmeq, neg, shl, bitwise operations -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem vd_mapM {α β} (g : α → β) (l : List α) : l.mapM (fun j => some (g j)) = some (l.map g) := by induction l <;> simp_all
theorem vd_getD {β} (g : Nat → β) (x : β) (h : j < n) : ((List.range n).map g).getD j x = g j := by simp [List.getD, h]
theorem vd_flat {α β γ} (g : α → β) (l : List α) : (l.map fun j => (g j, ([] : List γ))).flatMap (·.2) = [] := by induction l <;> simp_all
theorem vd_esize (size : BitVec 2) : isEsize (vdSize size) := by unfold isEsize; revert size; decide
set_option hygiene false in
macro "vd_three" : tactic => `(tactic| (
  simp only [A64.sem, vthree, v3el, isFloat, vd_mapM, vd_flat, vwrite, Arr.bits, hb, ours, decide_true, Bool.and_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h1
  obtain ⟨-, _, ⟨-, rfl⟩, rfl⟩ := h1))
set_option hygiene false in
macro "vd_decode " f:ident : tactic => `(tactic| (
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv1 Q with rfl | rfl <;> first | (exact absurd ok (by decide)) | (sail_run until [$f:ident]; exact q)))

theorem xVAdd (d n m : BitVec 5) (sub : Bool) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd d.toNat N (N / k : Nat) k m.toNat n.toNat sub) []
      (.v3 (if sub then .sub else .add) ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  have hb := arr_bits hN hk
  have l : k ≤ 64 := by unfold isEsize at hk; omega
  cases sub <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> vd_three
  all_goals
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    vec_loop (fun v => v.2.2) []
    ours_simp [vd_getD, hr.el (hk := hk), narrow_add, narrow_sub, wide_narrow]
theorem vAdd (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2 || Q == 1#1) = true) :
    Body (decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd Rd Rn Rm size U Q) []
      (.v3 (if U == 1#1 then .sub else .add) ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xVAdd _ _ _ _ _ _ (qBits_cases Q) (vd_esize size)) fun σ c _ K q => ?_
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd

theorem vd_mask (b : Bool) (l : k ≤ 64) : (tr k (0 - W.ofBool b)).setWidth k = if b = true then BitVec.allOnes k else 0#k := by
  rw [tr, wide_narrow _ l]; cases b
  · simp [W.ofBool]
  · show (BitVec.allOnes 64).setWidth k = _; ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi]; omega
theorem vd_wide_zero (x : BitVec k) (l : k ≤ 64) : x.setWidth 64 = 0#64 ↔ x = 0#k :=
  ⟨fun h => by rw [← wide_narrow x l, h]; simp, fun h => by simp [h]⟩
theorem vd_tst (x y : BitVec k) (l : k ≤ 64) : W.ofBool (Op.eval .eqz (x.setWidth 64 &&& y.setWidth 64) 0 0 = 0#64) = W.ofBool (!(x &&& y == 0#k)) := by
  rw [← BitVec.setWidth_and]; by_cases h : x &&& y = 0#k
  · simp [h, Op.eval, W.ofBool]
  · have := mt (vd_wide_zero _ l).1 h; simp [h, Op.eval, W.ofBool, -BitVec.setWidth_and, this]
theorem vd_eq (x y : BitVec k) (l : k ≤ 64) : Op.eval .eqz (x.setWidth 64 ^^^ y.setWidth 64) 0 0 = W.ofBool (x == y) := by
  rw [← BitVec.setWidth_xor]; apply ofBool_congr; simp [vd_wide_zero _ l, -BitVec.setWidth_xor]
theorem xVTst (d n m : BitVec 5) (tst : Bool) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd tst d.toNat N (N / k : Nat) k m.toNat n.toNat) []
      (.v3 (if tst then .cmtst else .cmeq) ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  have hb := arr_bits hN hk
  have l : k ≤ 64 := by unfold isEsize at hk; omega
  cases tst <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> vd_three
  all_goals
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    vec_loop (fun v => v.2.2.1) []
    ours_simp [vd_getD, A64.maskOf, eval_trunc, hr.el (hk := hk), vd_tst, vd_eq, vd_mask]
    simp
theorem vTst (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size != 3#2 || Q == 1#1) = true) :
    Body (decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd Rd Rn Rm size U Q) []
      (.v3 (if U == 0#1 then .cmtst else .cmeq) ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xVTst _ _ _ _ _ _ (qBits_cases Q) (vd_esize size)) fun σ c _ K q => ?_
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd

theorem xVNeg (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd d.toNat N (N / k : Nat) k n.toNat true) [] (.vunary .neg false ⟨k, N / k⟩ d.toNat n.toNat) none := by
  open_body
  have hb := arr_bits hN hk
  have l : k ≤ 64 := by unfold isEsize at hk; omega
  simp [A64.sem, vunary, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run
  vec_loop Prod.snd []
  ours_simp [hr.el (hk := hk), narrow_sub, wide_narrow]
  rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]; simp
theorem vNeg (Rd Rn : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (U == 1#1 && (size != 3#2 || Q == 1#1)) = true) :
    Body (decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd Rd Rn size U Q) [] (.vunary .neg false ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat) none := by
  refine .via (xVNeg _ _ _ _ (qBits_cases Q) (vd_esize size)) fun σ c _ K q => ?_
  rcases bv1 U with rfl | rfl
  · simp at ok
  vd_decode execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd

theorem vd_shl {sh : Nat} (x : BitVec k) (l : k ≤ 64) : (x.setWidth 64 <<< sh).setWidth k = x <<< sh := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]; grind
theorem xVShl (d n : BitVec 5) (N k sh : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_shift_left_sisd d.toNat N (N / k : Nat) k n.toNat sh) [] (.vshift .shl false ⟨k, N / k⟩ d.toNat n.toNat sh) none := by
  open_body
  have hb := arr_bits hN hk
  have l : k ≤ 64 := by unfold isEsize at hk; omega
  simp [A64.sem, vshift, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run
  vec_loop (fun v => v) []
  ours_simp [hr.el (hk := hk), vd_shl]
theorem vd_left : ∀ (immh : BitVec 4) (immb : BitVec 3), immh ≠ 0#4 → ((immh +++ immb).toNat : Int) - immhSize immh = ((immh +++ immb).toNat - immhSize immh : Nat) := by decide
theorem vShl (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) (ok : (immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3)) = true) :
    Body (decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd Rd Rn immb immh Q) []
      (.vshift .shl false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat ((immh +++ immb).toNat - immhSize immh)) none := by
  refine .via (xVShl _ _ _ _ _ (qBits_cases Q) (immh_esize immh)) fun σ c _ K q => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨h0, hq⟩ := ok
  sail_run [h0, immh_q immh Q hq, hsb4 immh h0, vd_left immh immb h0, qBits_int, ← immh_count] until [execute_aarch64_instrs_vector_shift_left_sisd]
  simpa only [← immh_count, qBits_int] using q

end SailArm
