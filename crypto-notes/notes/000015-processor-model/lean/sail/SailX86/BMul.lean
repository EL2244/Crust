import SailX86.BBmi
/-! # imul, bt, bts -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem trunc_int (p : Int) : to_bits_truncate (l := n) p = BitVec.ofInt n p := by
  ext j hj; simp only [to_bits_truncate, get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]; exact getLsbD_ofInt _ hj (by omega)
theorem imul_lo (a b : BitVec n) : BitVec.ofInt n (a.toInt * b.toInt) = a * b := by rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
theorem not_eqz (x : W) : Op.eval .eqz (Op.eval .eqz x 0#64 0#64) 0#64 0#64 = (~~~zb x).setWidth 64 := by unfold zb; by_cases h : x = 0#64 <;> simp [Op.eval, W.ofBool, h]
theorem sign_fill (x : BitVec n) (h : n = 32 ∨ n = 64) : (x.extractLsb' (n - 1) 1).signExtend n = x.sshiftRight (n - 1) := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', BitVec.getLsbD_sshiftRight]
  by_cases e : i = 0 <;> simp [hi, e, show ¬ n ≤ i by omega, show n - 1 + i < n ↔ i = 0 by omega, show i < 1 ↔ i = 0 by omega, show n - 1 < n by omega, -BitVec.getLsbD_eq_getElem]
  congr 1; by_cases n = 0 <;> simp [*, Nat.blt_eq]; omega
theorem hi_int (p : Int) : (BitVec.ofInt 128 p).extractLsb' 64 64 = BitVec.ofInt 64 (p / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]; simp; omega
theorem ovf64 (a b : W) : Op.eval .eqz (Op.eval .eqz (Op.eval .smulh a b 0#64 ^^^ Op.eval .sar (a * b) 63#64 0#64) 0#64 0#64) 0#64 0#64 =
    (~~~zb ((BitVec.ofInt 128 (a.toInt * b.toInt)).extractLsb' 64 64 ^^^ ((BitVec.ofInt 128 (a.toInt * b.toInt)).extractLsb' 63 1).signExtend 64)).setWidth 64 := by
  rw [not_eqz, hi_int, sar_nat _ 63 (by decide), ← slice_wide (m := 64) _ (by decide), setWidth_ofInt _ (by decide), imul_lo, sign_fill (n := 64) _ (.inr rfl)]; rfl
theorem ovf_low (p : W) : zb (p ^^^ (p.setWidth 32).signExtend 64) = zb (p.extractLsb' 32 32 ^^^ (p.extractLsb' 31 1).signExtend 32) := by
  unfold zb; congr 1; apply propext
  have b (i) (h : i < 32) : (p.extractLsb' 32 32 ^^^ (p.extractLsb' 31 1).signExtend 32).getLsbD i = (p ^^^ (p.setWidth 32).signExtend 64).getLsbD (32 + i) := by
    by_cases e : i = 0 <;> simp [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, h, e, show 32 + i < 64 by omega, show i < 1 ↔ i = 0 by omega, -BitVec.getLsbD_eq_getElem]
  constructor <;> intro h <;> ext i hi
  · rw [← BitVec.getLsbD_eq_getElem, b i hi, h]; simp
  · by_cases l : i < 32
    · simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, l, hi]
    · have := b (i - 32) (by omega); rw [show 32 + (i - 32) = i by omega, h] at this; rw [← BitVec.getLsbD_eq_getElem, ← this]; simp
theorem sx_mul (a b : BitVec 32) : a.signExtend 64 * b.signExtend 64 = BitVec.ofInt 64 (a.toInt * b.toInt) := by rw [BitVec.ofInt_mul]; rfl
theorem sx_int (a : BitVec 32) : (a.signExtend 64).toInt = a.toInt := BitVec.toInt_signExtend_of_le (by decide)
theorem lo32 (a b : BitVec 32) : (a.setWidth 64 * b.setWidth 64).setWidth 32 = a * b := by rw [BitVec.setWidth_mul _ _ (by decide)]; simp
theorem imulRm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xaf#8 && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (sI .imul [.r (reg4 h.r (regF bs (h.k + 1))) h.os, (h.rm bs (h.k + 1)).op h.os]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF] at *
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt r ((bs.getD (k + 1) 0#8).extractLsb' 3 3)
  cases w <;> rm_cases
  all_goals
    rw [sem_sI] at h1; x86_sem [imulTo, imulOverflow, X86.flagNot, Rm.op, reg4_lt, not16, Option.isNone_some] at h1
    subst h1
    open_access
    sail_run [hc.long, p, dg] using [sc] until [fetch_modrm]
    run_rm [trunc_int, sx_int, BitVec.signExtend_eq]
    post_plain
    try ours_simp [hr.g, op_mul]
    regs_vals <;> simp (disch := omega) only [slice_zero, wn32, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, seval]
  iterate 2
    exact congrArg _ ((lo32 ..).trans (imul_lo ..).symm)
    iterate 2 exact (not_eqz _).trans (by rw [ovf_low, sx_mul])
  iterate 2
    exact (imul_lo ..).symm
    iterate 2 exact ovf64 ..
/-- imul by a constant of n bytes -/
theorem imulImm (n : Nat) (o : Byte) (ho : n = 1 ∧ o = 0x6b#8 ∨ n = 4 ∧ o = 0x69#8) (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == o && h.w && bs.length == (h.rm bs h.k).fin + n) = true) :
    Executes bs [] (sI .imul [.r (reg4 h.r (regF bs h.k)) 64, (h.rm bs h.k).op 64, .imm ((imm bs (h.rm bs h.k).fin n).signExtend 64)]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rm_cases
  all_goals
    rw [sem_sI] at h1; x86_sem [imulTo, imulOverflow, X86.flagNot, Rm.op, reg4_lt, not16, Option.isNone_some] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm]
    run_rm [trunc_int]
    post_plain
    try ours_simp [hr.g, op_mul]
    regs_vals <;> simp only [slice_zero, BitVec.setWidth_eq, seval] <;> first | exact ovf64 .. | exact (imul_lo ..).symm
theorem bt_bit (a : BitVec n) (k : Nat) : (a >>> k).extractLsb' 0 1 = a.extractLsb' k 1 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem]
theorem bts_val (a : W) (k : Nat) (h : k < 64) : BitVec.updateSubrange' a k 1 1#1 = a ||| 1#64 <<< k := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases e : i = k
  · simp [e, h]
  · rw [if_neg (by omega)]; by_cases i < k <;> simp [*]; omega
theorem btF (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xba#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3 &&
      (regF bs (h.k + 1) == 4#3 || regF bs (h.k + 1) == 5#3 && h.w)) = true) :
    Executes bs [] (sI (if regF bs (h.k + 1) = 4#3 then .bt else .bts) [.r (h.rm bs (h.k + 1)).n h.os, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, rg⟩, hl⟩, dg⟩ := ok
  simp only [Hd.rm, Hd.os, regF, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD (k + 1) 0#8).extractLsb' 0 3)
  generalize hc8 : bs.getD (k + 2) 0#8 = c8 at *
  have e : (c8.extractLsb' 0 5).toNat = c8.toNat % 32 ∧ (c8.extractLsb' 0 6).toNat = c8.toNat % 64 := by simp
  rcases dg with dg | ⟨dg, rfl⟩ <;> try cases w
  all_goals
    rw [sem_sI] at h1; simp only [dg, seval, if_true, if_false] at h1
    x86_sem [bitTest, countBits, reg4_lt, not16] at h1
    subst h1
    open_access
    sail_run [hc.long, p, o] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, hc8, tm]
    post_plain
    ours_simp [hr.g]
    regs_vals <;> simp (disch := omega) only [op_shr, op_shl, bt_bit, slice_wide, slice_slice, Nat.add_zero, Nat.zero_add, e, bts_val]

end SailX86
