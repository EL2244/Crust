import SailX86.BShift
/-! # mulx, rorx, sarx, shlx, shrx, andn, bzhi -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option hygiene false in
macro "vex_open" : tactic => `(tactic| (
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok))
theorem tm16 (v : Nat) (h : v < 16) : ((v : Int).tmod 16).toNat = v := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
attribute [local sail_simp] vex_gpr_size
theorem trunc_nat (p : Nat) : (to_bits_truncate (l := n) (p : Int)).toNat = p % 2 ^ n := by
  rw [to_bits_truncate, get_slice_int, BitVec.extractLsb'_toNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
theorem mul_lo (a b : W) : (to_bits_truncate (l := 128) ((a.toNat : Int) * b.toNat)).extractLsb' 0 64 = a * b := by
  apply BitVec.eq_of_toNat_eq; rw [← Int.natCast_mul, BitVec.extractLsb'_toNat, trunc_nat, BitVec.toNat_mul]; omega
theorem mul_hi (a b : W) : (to_bits_truncate (l := 128) ((a.toNat : Int) * b.toNat)).extractLsb' 64 64 = Op.eval .umulh a b 0 := by
  have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  apply BitVec.eq_of_toNat_eq; rw [← Int.natCast_mul, BitVec.extractLsb'_toNat, trunc_nat, Nat.shiftRight_eq_div_pow]; simp only [Op.eval, BitVec.toNat_ofNat]
  generalize a.toNat * b.toNat = p at *; omega
theorem op_mul : Op.eval .mul a b c = a * b := rfl
theorem mulxF (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 3#2 && h.op == 0xf6#8 && h.w && !h.l && bs.length == (h.rm bs).fin && vexOk [.bmi] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.bmi] (sI .mulx [.r (reg4 h.r (regF bs h.k)) 64, .r h.v 64, (h.rm bs).op 64]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  obtain ⟨f1, f2⟩ := F .bmi (.head _)
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    rw [sem_sI] at h1; x86_sem [Rm.op, reg4_lt, not16, show ¬ 16 ≤ v by omega, Option.isNone_some] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [f1, f2, tm16 v hv, mul_lo, mul_hi]
    post_plain
    refine Regs.setG (Regs.setG (by sail_inv) hv ?_) hd ?_ <;> simp (disch := first | omega | exact reg4_lt _ _ | decide) only [op_mul, rdx, hr.g, sail_simp, seval, BitVec.setWidth_eq]
theorem op_shl (a : W) (b : BitVec n) (h : n ≤ 6) : Op.eval .shl a (b.setWidth 64) c = a <<< b.toNat := by
  have := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h)
  simp only [Op.eval, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]; rw [if_pos (by omega)]
theorem op_shr (a : W) (b : BitVec n) (h : n ≤ 6) : Op.eval .shr a (b.setWidth 64) c = a >>> b.toNat := by
  have := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h)
  simp only [Op.eval, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]; rw [if_pos (by omega)]
theorem op_sar (a : W) (b : BitVec n) (h : n ≤ 6) : Op.eval .sar a (b.setWidth 64) c = a.sshiftRight b.toNat := by
  have := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h)
  simp only [Op.eval, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), show min b.toNat 63 = b.toNat by omega]
theorem shiftX (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp != 0#2 && h.op == 0xf7#8 && !h.l && bs.length == (h.rm bs).fin && vexOk [.bmi] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.bmi] (sI (xMn h.pp) [.r (reg4 h.r (regF bs h.k)) h.os, (h.rm bs).op h.os, .r h.v h.os]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, p0⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.os, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  obtain ⟨f1, f2⟩ := F .bmi (.head _)
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rcases bv2 pp with rfl | rfl | rfl | rfl <;> (try exact absurd p0 (by decide)) <;> rm_cases <;> cases w
  all_goals
    rw [sem_sI] at h1; simp only [xMn, seval, if_true, if_false] at h1; x86_sem [ternary, countBits, Rm.op, reg4_lt, not16, hv] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [f1, f2, tm16 v hv, b_sar]
    post_plain
    refine Regs.setG (by sail_inv) hd ?_
    simp (disch := first | omega | exact reg4_lt _ _ | exact BitVec.isLt _) only [op_shl, op_shr, op_sar, hr.g, slice_zero, nar_shl, nar_shr, nar_sar, wn32, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, BitVec.signExtend_eq, seval]
theorem rorxF (bs h) (H : vhd bs = some h) (ok : (h.map == 3 && h.pp == 3#2 && h.op == 0xf0#8 && h.w && !h.l && h.v == 0 && bs.length == (h.rm bs).fin + 1 && vexOk [.bmi] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.bmi] (sI .rorx [.r (reg4 h.r (regF bs h.k)) 64, (h.rm bs).op 64, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  obtain ⟨f1, f2⟩ := F .bmi (.head _)
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  have e (c : Byte) : (c.extractLsb' 0 6).toNat = c.toNat % 64 := by simp
  rm_cases
  all_goals
    rw [sem_sI] at h1; x86_sem [ternary, Rm.op, reg4_lt, not16, b8, Shift.value] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [f1, f2, e, rotr]
    post_plain
    refine Regs.setG (by sail_inv) hd ?_
    generalize BitVec.toNat (bs.getD _ 0#8) % 64 = n
    rw [show (64 - (n : Int)).toNat = 64 - n by omega]
    split
    · subst n; val_simp [hr.g _ (reg4_lt ..)]
    · val_simp [hr.g _ (reg4_lt ..)]
theorem andnF (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 0#2 && h.op == 0xf2#8 && h.w && !h.l && bs.length == (h.rm bs).fin && vexOk [.bmi] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.bmi] (sI .andn [.r (reg4 h.r (regF bs h.k)) 64, .r h.v 64, (h.rm bs).op 64]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  obtain ⟨f1, f2⟩ := F .bmi (.head _)
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    rw [sem_sI] at h1; x86_sem [ternary, Rm.op, reg4_lt, not16, hv, logicFlags, zs] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [f1, f2, tm16 v hv]
    post_plain
    try ours_simp [hr.g]
    regs_vals <;> b_vals [slice_zero]
theorem bz_facts : ∀ c : Byte, (min_u (to_bits (l := 9) c.toNat) 64#9).toNat = min c.toNat 64 ∧ (is_ge_u (to_bits (l := 9) c.toNat) 64#9).setWidth 64 = Op.eval .ltu 63#64 (c.setWidth 64) 0 := by decide +kernel
theorem bz_val (a : W) (c : Byte) : a &&& (Op.eval .shl 1#64 (c.setWidth 64) 0 - 1#64) = (a <<< (64 - ((min c.toNat 64 : Nat) : Int)).toNat) >>> (64 - ((min c.toNat 64 : Nat) : Int)).toNat := by
  have : ∀ c : Byte, Op.eval .shl 1#64 (c.setWidth 64) 0 - 1#64 = BitVec.allOnes 64 >>> (64 - min c.toNat 64) := by decide +kernel
  rw [this, show (64 - ((min c.toNat 64 : Nat) : Int)).toNat = 64 - min c.toNat 64 by omega]
  generalize hm : 64 - min c.toNat 64 = m
  ext i hi; by_cases e : m + i < 64 <;> simp [← BitVec.getLsbD_eq_getElem, e, -BitVec.reduceAllOnes]
theorem bzhiF (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 0#2 && h.op == 0xf5#8 && h.w && !h.l && bs.length == (h.rm bs).fin && vexOk [.bmi] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.bmi] (sI .bzhi [.r (reg4 h.r (regF bs h.k)) 64, (h.rm bs).op 64, .r h.v 64]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  obtain ⟨f1, f2⟩ := F .bmi (.head _)
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    rw [sem_sI] at h1; x86_sem [ternary, Rm.op, reg4_lt, not16, hv, zs] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [f1, f2, tm16 v hv, fun c => (bz_facts c).1]
    post_plain
    try ours_simp [hr.g]
    regs_vals <;> (try simp only [bz_val, fun c => (bz_facts c).2]) <;> b_vals [slice_zero]

end SailX86
