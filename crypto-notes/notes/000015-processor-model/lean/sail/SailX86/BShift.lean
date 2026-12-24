import SailX86.BBase
/-! # shl, shr, sar; shld, shrd -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem cnt_facts : ∀ n < 64, 0 < n → zb (to_bits (l := 6) n) = 0#1 ∧ is_eq (to_bits (l := 6) n) 1#6 = (if n = 1 then 1#1 else 0#1) ∧ is_ge_u (to_bits (l := 7) n) 64#7 = 0#1 ∧
    (n < 32 → is_ge_u (to_bits (l := 7) n) 32#7 = 0#1 ∧ min_u (to_bits (l := 7) (n - 1)) 31#7 = BitVec.ofNat 7 (n - 1) ∧ min_u (to_bits (l := 7) n) 32#7 = BitVec.ofNat 7 n ∧ is_gt_u (to_bits (l := 7) n) 32#7 = 0#1) ∧
    min_u (to_bits (l := 7) (n - 1)) 63#7 = BitVec.ofNat 7 (n - 1) ∧ min_u (to_bits (l := 7) n) 64#7 = BitVec.ofNat 7 n ∧ is_gt_u (to_bits (l := 7) n) 64#7 = 0#1 := by decide +kernel
structure Cnt (n : Nat) : Prop where
  a1 : zb (to_bits (l := 6) n) = 0#1
  a2 : is_eq (to_bits (l := 6) n) 1#6 = if n = 1 then 1#1 else 0#1
  a3 : is_ge_u (to_bits (l := 7) n) 64#7 = 0#1
  a4 : n < 32 → is_ge_u (to_bits (l := 7) n) 32#7 = 0#1 ∧ min_u (to_bits (l := 7) (n - 1)) 31#7 = BitVec.ofNat 7 (n - 1) ∧ min_u (to_bits (l := 7) n) 32#7 = BitVec.ofNat 7 n ∧ is_gt_u (to_bits (l := 7) n) 32#7 = 0#1
  a5 : min_u (to_bits (l := 7) (n - 1)) 63#7 = BitVec.ofNat 7 (n - 1) ∧ min_u (to_bits (l := 7) n) 64#7 = BitVec.ofNat 7 n ∧ is_gt_u (to_bits (l := 7) n) 64#7 = 0#1
  i2 : ((n : Int) - 1).toNat = n - 1
  i3 : ((128 - (n : Int)).tmod 64).toNat = 64 - n ∧ (n < 32 → ((96 - (n : Int)).tmod 64).toNat = 32 - n)
  i4 : (BitVec.ofNat 7 (n - 1)).toNat = n - 1 ∧ (BitVec.ofNat 7 n).toNat = n
  i5 : (128 - (n : Int)).toNat = 128 - n ∧ (64 - (n : Int)).toNat = 64 - n
theorem cnt (h0 : 0 < n) (h : n < 64) : Cnt n := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := cnt_facts n h h0
  refine ⟨a1, a2, a3, a4, a5, by omega, ?_, by simp; omega, by omega⟩
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]; omega
theorem tm (c : Byte) : ((c.toNat : Int).tmod 32).toNat = c.toNat % 32 ∧ ((c.toNat : Int).tmod 64).toNat = c.toNat % 64 := ⟨rfl, rfl⟩
theorem b8 (c : Byte) : (c.setWidth 64).toNat = c.toNat := by have := c.isLt; simp; omega
structure Eqn (a b : Nat) : Prop where e : a = b
set_option hygiene false in
macro "reg_rm" : tactic => `(tactic| (
  obtain ⟨isReg, n, m, fin⟩ := R
  obtain rfl : isReg = true := rg
  obtain ⟨md, rfl, rfl, nb⟩ := rmo_reg hR))
set_option hygiene false in
/-- cn: the count, hn its equation, C its facts -/
macro "count_cases" : tactic => `(tactic| (
  cases w <;> simp only [Bool.false_eq_true, if_true, if_false] at n0 h1
  case' false => generalize hn' : c8.toNat % 32 = cn at *; have lt : cn < 32 := by omega
  case' true => generalize hn' : c8.toNat % 64 = cn at *; have lt : cn < 64 := by omega
  all_goals
    have hn := Eqn.mk hn'; clear hn'
    have C := cnt n0 (by omega)))
theorem cb : 2 ^ countBits 32 = 32 ∧ 2 ^ countBits 64 = 64 := ⟨rfl, rfl⟩
set_option hygiene false in
macro "shift_run" : tactic => `(tactic| (
    rw [sem_sI, dg] at h1; simp only [shMn, seval, if_true, if_false] at h1
    x86_sem [shift, shiftImm, b8, cb, hn.e, reg4_lt, not16, show cn ≠ 0 by omega, show ¬ 64 ≤ cn by omega, show 32 ≤ cn ↔ ¬ cn < 32 by omega, lt, n1, Shift.value, zs] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, hc8, tm, hn.e, C.a1, C.a2, C.a3, C.a4, C.a5, n1, b_sar, Int.add_zero, Int.toNat_natCast, C.i2, C.i3, C.i4]
    post_plain
    ours_simp [hr.g]
    regs_vals <;> b_vals []))
theorem shiftImm8 (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xc1#8 && (h.rm bs h.k).isReg && bs.length == h.k + 2 && (regF bs h.k == 4#3 || regF bs h.k == 5#3 || regF bs h.k == 7#3) &&
      decide (0 < (bs.getD (h.k + 1) 0#8).toNat % h.os)) = true) :
    Executes bs [] (sI (shMn (regF bs h.k)) [.r (h.rm bs h.k).n h.os, .imm ((bs.getD (h.k + 1) 0#8).setWidth 64)]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, dg⟩, n0⟩ := ok
  simp only [Hd.rm, Hd.os, regF, Bool.or_eq_true, beq_iff_eq] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  generalize hc8 : bs.getD (k + 1) 0#8 = c8 at *
  count_cases
  all_goals rcases dg with (dg | dg) | dg <;> by_cases n1 : cn = 1
  all_goals shift_run
theorem shiftOne (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xd1#8 && (h.rm bs h.k).isReg && bs.length == h.k + 1 && (regF bs h.k == 4#3 || regF bs h.k == 5#3 || regF bs h.k == 7#3)) = true) :
    Executes bs [] (sI (shMn (regF bs h.k)) [.r (h.rm bs h.k).n h.os, .imm 1]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, dg⟩ := ok
  simp only [Hd.rm, Hd.os, regF, Bool.or_eq_true, beq_iff_eq] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  cases w <;> rcases dg with (dg | dg) | dg
  all_goals
    rw [sem_sI, dg] at h1; simp only [shMn, seval, if_true, if_false] at h1
    x86_sem [shift, shiftImm, cb, reg4_lt, not16, Shift.value, zs] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, b_sar]
    post_plain
    ours_simp [hr.g]
    regs_vals <;> b_vals []
theorem blend_shl (a : W) (n : Nat) (h : n < 64) : blend a (a <<< n) (~~~zb (to_bits (l := 6) n)) = a <<< n := by
  by_cases e : n = 0
  · subst e; rw [show ~~~zb (to_bits (l := 6) 0) = 0#1 by decide +kernel, blend_zero]; simp
  · rw [(cnt (by omega) h).a1]; exact blend_one ..
theorem shlCl (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xd3#8 && (h.rm bs h.k).isReg && bs.length == h.k + 1 && regF bs h.k == 4#3 && h.w) = true) :
    Executes bs [] (sI .shl [.r (h.rm bs h.k).n 64, .r 1 8]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, dg⟩, rfl⟩ := ok
  simp only [Hd.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  rw [sem_sI] at h1
  x86_sem [shift, shiftCl, reg4_lt, not16, Shift.varValue, countBits] at h1
  subst h1
  open_access
  sail_run [hc.long] using [sc] until [fetch_modrm_raw]
  sail_run [p, hc.long, md, dg, tm]
  post_plain
  ours_simp [hr.g, rcx]
  regs_vals
  rw [blend_shl _ _ (Nat.mod_lt _ (by decide))]
  have : (((get σ GPR)[1]! : W).extractLsb' 0 8).toNat % 64 = (((G σ 1).extractLsb' 0 6).setWidth 64).toNat := by unfold G; simp; omega
  rw [this]; simp only [Op.eval]; rw [if_pos (by simp; omega), ← hr.g 1 (by decide)]

theorem min7 {n : Nat} (C : Cnt n) : (min_u (to_bits (l := 7) n) 64#7).toNat = n := by rw [C.a5.2.1, C.i4.2]
theorem shld_val (a b : W) (n : Nat) (h0 : 0 < n) (h : n < 64) : ((a ++ b) <<< n).extractLsb' 64 64 = a <<< n ||| b >>> (64 - n) := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  have := BitVec.getLsbD_of_ge b (64 - n + i)
  by_cases c : i < n <;> simp [hi, c, show 64 + i < 128 by omega, show ¬ 64 + i < n by omega, show 64 + i - n < 64 ↔ i < n by omega]
  · congr 1; omega
  · rw [this (by omega), show 64 + i - n - 64 = i - n by omega]; simp
theorem shrd_val (a b : W) (n : Nat) (h0 : 0 < n) (h : n < 64) : ((b ++ a) >>> n).extractLsb' 0 64 = a >>> n ||| b <<< (64 - n) := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  have := BitVec.getLsbD_of_ge a (n + i)
  by_cases c : n + i < 64 <;> simp [hi, c, show i < 64 - n ↔ n + i < 64 by omega]
  rw [this (by omega), show n + i - 64 = i - (64 - n) by omega]; simp
theorem dshift (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && h.w && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3 && (bs.getD h.k 0#8 == 0xa4#8 || bs.getD h.k 0#8 == 0xac#8) &&
      decide (0 < (bs.getD (h.k + 2) 0#8).toNat % 64)) = true) :
    Executes bs [] (sI (if bs.getD h.k 0#8 = 0xa4#8 then .shld else .shrd) [.r (h.rm bs (h.k + 1)).n 64, .r (reg4 h.r (regF bs (h.k + 1))) 64, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, dg⟩, n0⟩ := ok
  simp only [Hd.rm, regF, Bool.or_eq_true, beq_iff_eq] at *
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD (k + 1) 0#8).extractLsb' 0 3)
  generalize hc8 : bs.getD (k + 2) 0#8 = c8 at *
  generalize hn' : c8.toNat % 64 = cn at *; have lt : cn < 64 := by omega
  have hn := Eqn.mk hn'; clear hn'
  have C := cnt n0 lt
  rcases dg with dg | dg
  all_goals
    rw [sem_sI, dg] at h1; simp only [seval, if_true, if_false] at h1
    x86_sem [doubleShift, b8, hn.e, reg4_lt, not16, show cn ≠ 0 by omega, zs] at h1
    subst h1
    open_access
    sail_run [hc.long, p, dg] using [sc] until [fetch_modrm]
    sail_run [p, hc.long, md, hc8, tm, hn.e, C.a1, C.a5, min7 C, Int.add_zero, Int.toNat_natCast, C.i2, C.i4, C.i5, shld_val _ _ _ n0 lt, shrd_val _ _ _ n0 lt]
    post_plain
    ours_simp [hr.g]
    regs_vals <;> b_vals [show 128 - cn - 64 = 64 - cn by omega]
theorem shiftZero (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xc1#8 && h.w && (h.rm bs h.k).isReg && bs.length == h.k + 2 && (regF bs h.k == 4#3 || regF bs h.k == 5#3) &&
      bs.getD (h.k + 1) 0#8 == 0#8) = true) : Executes bs [] (sI (shMn (regF bs h.k)) [.r (h.rm bs h.k).n 64, .imm 0]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, dg⟩, hc8⟩ := ok
  simp only [Hd.rm, regF, Bool.or_eq_true, beq_iff_eq] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  rcases dg with dg | dg
  all_goals
    rw [sem_sI, dg] at h1; simp only [shMn, seval, if_true, if_false] at h1
    x86_sem [shift, shiftImm, cb, reg4_lt, not16, Option.isNone_none] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, hc8, show zb (0#6) = 1#1 from rfl]
    post_plain
    regs_vals
    rw [hr.g _ hn]; split
    · subst n; rfl
    · rfl

end SailX86
