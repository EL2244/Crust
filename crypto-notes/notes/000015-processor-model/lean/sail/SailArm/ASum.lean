import SailArm.AExt
/-! # add, sub with an immediate or an extended register; adc, sbc -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 400000

theorem a_sp_val {x : BitVec 64} {v : W} (h : tr 64 v = x.setWidth 64) : v = x := by simpa [tr] using h
theorem a_wr_sp32 : wr 32 32 v = none := rfl
set_option hygiene false in
/-- ours is evaluated, for a second source with the value hb -/
macro "a_sum " hb:term : tactic => `(tactic| (
  rcases orSp_cases n with ⟨hn, en⟩ | ⟨hn, en⟩ <;> rcases orSp_cases d with ⟨hd, ed⟩ | ⟨hd, ed⟩ <;> cases setf <;> cases sub <;>
    simp [aDst, en, ed, ours, Option.bind_eq_some_iff, show n.toNat < 31 → n.toNat ≠ 31 by omega, hn] at h1
  all_goals
    first | (have : ∃ _, wr _ 32 _ = _ ∧ _ := h1; clear this; rcases hw with rfl | rfl <;> simp [a_wr_sp32, ours] at h1; take_sem; have hw : 64 = 32 ∨ 64 = 64 := .inr rfl) | take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    have ha := hr.rd (sym := sym) (nx := s.rip + 4) (ld := fun _ => 0) n.isLt l
    have hb := $hb
    sail_run [slice_zero (n := 64)] using [a_extendReg]
    post_plain
    ours_simp [ha, hb, hr.sp, tr_eq (X _ _), tr_eq (get σ SP_EL0)]
    first | sum_done d.isLt | exact hr.setSp (a_sp_val (awc_val hw (add_val hw))) | exact hr.setSp (a_sp_val (awc_val hw (sub_val hw)))))

theorem xAddImm (d n : BitVec 5) (sf setf sub : Bool) (imm : BitVec (width sf)) :
    Body (execute_aarch64_instrs_integer_arithmetic_add_sub_immediate d.toNat (width sf) imm n.toNat setf sub) []
      (.addsub sub setf sf (aDst setf d) (orSp n) (.imm (imm.setWidth 64))) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem, src] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  have li : (imm.setWidth 64).toNat < 2 ^ w := by rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) imm.isLt
  rw [if_pos li] at h1
  generalize hi : imm.setWidth 64 = i at h1
  a_sum hi.symm

theorem addImm (Rd Rn : BitVec 5) (imm12 : BitVec 12) (sh S op sf : BitVec 1) (_ : true = true) :
    Body (decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf) []
      (.addsub (op == 1#1) (S == 1#1) (sf == 1#1) (aDst (S == 1#1) Rd) (orSp Rn) (.imm (aImm imm12 sh))) none := by
  have e : aImm imm12 sh = ((aImm imm12 sh).setWidth (width (sf == 1#1))).setWidth 64 := by
    rcases bv1 sf with rfl | rfl <;> rcases bv1 sh with rfl | rfl <;> simp [aImm, width]
  rw [e]
  refine .via (xAddImm _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> rcases bv1 sh with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_arithmetic_add_sub_immediate] <;> simpa [aImm, width] using q

theorem xAddExt (d n m : BitVec 5) (sf setf sub : Bool) (ty : ExtendType) (k : Nat) :
    Body (execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg d.toNat (width sf) ty m.toNat n.toNat setf k sub) []
      (.addsub sub setf sf (aDst setf d) (orSp n) (.ext m.toNat (aExt ty) k)) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem, src, rd_bv] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  by_cases hk : 4 < k
  · simp [hk] at h1
  have hk' : k ≤ 4 := by omega
  simp only [hk, if_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h1
  generalize hi : ((A64.ext (aExt ty) _).shl k).trunc w = i at h1
  have hb {σ} (R : Regs s.reg σ) : i.eval sym (s.rip + 4) s.reg (fun _ => 0) = ((aExtV ty (X σ m.toNat) <<< k).setWidth w).setWidth 64 := by
    rw [← hi, eval_trunc l, eval_shl (by omega), ← a_evalExt (sym := sym) (nx := s.rip + 4) (ld := fun _ => 0) R m.isLt]; cases ty <;> rfl
  clear hi
  a_sum (hb hr)
theorem extendOf_eq : ∀ x, extendOf x = aExt (aExtTy x) := by decide
theorem addExt (Rd Rn : BitVec 5) (imm3 o : BitVec 3) (Rm : BitVec 5) (S op sf : BitVec 1) (ok : decide (imm3.toNat ≤ 4) = true) :
    Body (decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg Rd Rn imm3 o Rm S op sf) []
      (.addsub (op == 1#1) (S == 1#1) (sf == 1#1) (aDst (S == 1#1) Rd) (orSp Rn) (.ext Rm.toNat (extendOf o) imm3.toNat)) none := by
  simp only [extendOf_eq] at *
  refine .via (xAddExt _ _ _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> simp at ok <;> sail_run using [a_decodeExt] until [execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg] <;> exact q

/-! ## Carries -/

theorem a_bit_wide (c : BitVec 1) (h : 0 < w) (l : w ≤ 64) : (c.setWidth 64 &&& 1).setWidth w = c.setWidth w := by
  rcases bv1 c with rfl | rfl <;> simp [one_wide, h, l]
theorem adc_val {x y : BitVec w} {c : BitVec 1} (hw : w = 32 ∨ w = 64) : (Op.eval .adc (x.setWidth 64) (y.setWidth 64) (c.setWidth 64)).setWidth w = x + y + c.setWidth w := by
  have : w ≤ 64 := by omega
  simp only [Op.eval]; rw [narrow_add _ _ this, narrow_add _ _ this, wide_narrow _ this, wide_narrow _ this, a_bit_wide _ (by omega) this]
theorem sbc_val {x y : BitVec w} {c : BitVec 1} (hw : w = 32 ∨ w = 64) :
    (Op.eval .sbb (x.setWidth 64) (y.setWidth 64) (W.ofBool (c.setWidth 64 = 0#64))).setWidth w = x + ~~~y + c.setWidth w := by
  have : w ≤ 64 := by omega
  simp only [Op.eval]; rw [narrow_sub _ _ this, narrow_sub _ _ this, wide_narrow _ this, wide_narrow _ this, sub_eq_add x y]
  rcases bv1 c with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [W.ofBool, BitVec.add_sub_cancel]
theorem adc_c (c : BitVec 1) : (c.setWidth 64).toNat % 2 = c.toNat := by revert c; decide
theorem sbc_c (c : BitVec 1) : (W.ofBool (c.setWidth 64 = 0#64)).toNat % 2 + c.toNat = 1 := by revert c; decide
theorem xAdc (d n m : BitVec 5) (sf setf sub : Bool) :
    Body (execute_aarch64_instrs_integer_arithmetic_add_sub_carry d.toNat (width sf) m.toNat n.toNat setf sub) [] (.adcsbc sub setf sf d.toNat n.toNat m.toNat) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  cases sub <;> cases setf <;> simp [ours] at h1 <;> take_sem <;> obtain ⟨rfl, rfl⟩ := step_plain h2 <;> open_does <;> sail_run <;> post_plain <;>
    ours_simp [hr.rd, hr.c, tr_eq (X _ _)]
  · exact hr.setX d.isLt (awc_val hw (adc_val hw))
  · exact hr.flagsX d.isLt (add_flags hw (adc_c _) (adc_val hw)) rfl (awc_val hw (adc_val hw))
  · exact hr.setX d.isLt (awc_val hw (sbc_val hw))
  · exact hr.flagsX d.isLt (sub_flags hw (sbc_c _) (sbc_val hw)) rfl (awc_val hw (sbc_val hw))
theorem adcForm (Rd Rn Rm : BitVec 5) (S op sf : BitVec 1) (_ : true = true) :
    Body (decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf) [] (.adcsbc (op == 1#1) (S == 1#1) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xAdc _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_arithmetic_add_sub_carry] <;> exact q

end SailArm
