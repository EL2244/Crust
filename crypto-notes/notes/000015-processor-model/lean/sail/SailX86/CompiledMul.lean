import SailX86.BMul
/-! # imul of 32 bits by a constant; not, mul, div -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem imul32_lo (a b : BitVec 32) : ((a.setWidth 64 * b.setWidth 64).setWidth 32).setWidth 64 = ((BitVec.ofInt 64 (a.toInt * b.toInt)).setWidth 32).setWidth 64 := by
  rw [lo32, setWidth_ofInt _ (by decide), imul_lo]
theorem imul32_ov (a b : BitVec 32) : Op.eval .eqz (Op.eval .eqz (a.signExtend 64 * b.signExtend 64 ^^^ ((a.signExtend 64 * b.signExtend 64).setWidth 32).signExtend 64) 0#64 0#64) 0#64 0#64 =
    (~~~zb ((BitVec.ofInt 64 (a.toInt * b.toInt)).extractLsb' 32 32 ^^^ ((BitVec.ofInt 64 (a.toInt * b.toInt)).extractLsb' 31 1).signExtend 32)).setWidth 64 :=
  (not_eqz _).trans (by rw [ovf_low, sx_mul])
theorem imulImm32 (n : Nat) (o : Byte) (ho : n = 1 ∧ o = 0x6b#8 ∨ n = 4 ∧ o = 0x69#8) (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == o && !h.w && bs.length == (h.rm bs h.k).fin + n) = true) :
    Executes bs [] (sI .imul [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs h.k).op 32, immOf 32 ((imm bs (h.rm bs h.k).fin n).signExtend 64)]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, regF, immOf] at *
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
    run_rm [trunc_int, sx_int, BitVec.signExtend_eq]
    post_plain
    try ours_simp [hr.g, op_mul]
    regs_vals <;> simp (disch := omega) only [slice_zero, wn32, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, seval] <;>
      first | with_reducible exact imul32_lo _ _ | with_reducible exact imul32_ov _ _
theorem cat_nat (d a : W) : (d ++ a).toNat = d.toNat * 2 ^ 64 + a.toNat := by rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]
theorem op_div (d a c : W) : Op.eval .div2 d a c = BitVec.ofNat 64 ((d ++ a).toNat / c.toNat) ∧ Op.eval .rem2 d a c = BitVec.ofNat 64 ((d ++ a).toNat % c.toNat) := by
  rw [cat_nat]; simp only [Op.eval, and_self]
theorem div_small (d a c : W) (h : d.toNat < c.toNat) : (d ++ a).toNat / c.toNat < 2 ^ 64 := by
  have := a.isLt
  have : (d.toNat + 1) * 2 ^ 64 ≤ c.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
  rw [cat_nat]; exact Nat.div_lt_of_lt_mul (by omega)
theorem div_rest (n c : Nat) : (n : Int) - (n / c : Nat) * c = (n % c : Nat) := by
  have := Nat.div_add_mod' n c
  rw [← Int.natCast_mul]; omega
theorem div_spec {c : W} (hc : Cfg σ) (h : (G σ 2).toNat < c.toNat) : exec_div c σ =
    .ok () (set (set (set (set (set (set (setG (setG σ 0 (Op.eval .div2 (G σ 2) (G σ 0) c)) 2 (Op.eval .rem2 (G σ 2) (G σ 0) c)) CF 0#1) OF 0#1) SF 0#1) ZF 0#1) AF 0#1) PF 0#1) := WP.eq (by
  have b := div_small _ (G σ 0) _ h
  rw [(op_div ..).1, (op_div ..).2]
  generalize hN : (G σ 2 ++ G σ 0).toNat = N at *
  generalize hq : N / c.toNat = q at *
  have a : (N : Int).tdiv c.toNat = q := hq ▸ tdiv_nat ..
  have e : (N : Int) - q * c.toNat = (N % c.toNat : Nat) := hq ▸ div_rest ..
  generalize N % c.toNat = m at *
  sail_run [hN, a, e, trunc_int, BitVec.ofInt_natCast]
  exact ⟨rfl, rfl⟩)
theorem group3 (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xf7#8 && (h.rm bs h.k).isReg && (regF bs h.k == 2#3 || h.w && (regF bs h.k == 4#3 || regF bs h.k == 6#3)) && bs.length == h.k + 1) = true) :
    Executes bs [] (sI (if regF bs h.k = 2#3 then .not else if regF bs h.k = 4#3 then .mul else .div) [.r (h.rm bs h.k).n h.os]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, dg⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  have g0 : s.reg 0 = G σ 0 := hr.g 0 (by decide)
  have g2 : s.reg 2 = G σ 2 := hr.g 2 (by decide)
  have two (n) (hn : n < 16) (u v : W) : upd (upd s.reg 0 u) 2 v n = if 2 = n then v else if 0 = n then u else G σ n := by rw [upd_ite, upd_ite, hr.g _ hn]
  rcases dg with dg | ⟨rfl, dg | dg⟩ <;> (try cases w) <;> rw [sem_sI] at h1 <;> simp only [dg, seval, if_true, if_false] at h1 <;> x86_sem [X86.flagNot, reg4_lt, not16] at h1 <;> subst h1
  iterate 2
    open_access
    sail_run [p, hc.long, md, dg] using [sc]
    post_plain
    exact Regs.setG (by sail_inv) hd (by rw [hr.g _ hd]; try val_simp [tr])
  · open_access
    sail_run [p, hc.long, md, dg, mul_lo, mul_hi] using [sc]
    post_plain
    ours_simp [hr.g, rax, rdx, op_mul, g0]
    regs_vals <;> first | exact not_eqz _ | exact two _ ‹_› ..
  · have rq := fi.2 _ (.head _)
    ours_simp [rdx, hr.g 2 (by decide), hr.g _ hd] at rq
    have lt : (G σ 2).toNat < (G σ (reg4 b ((bs.getD k 0#8).extractLsb' 0 3))).toNat := by simpa [Op.eval, W.ofBool] using rq
    open_access
    sail_run [p, hc.long, md, dg] using [sc] until [exec_div]
    refine .of_eq (div_spec (by sail_inv) (by simpa only [sail_simp] using lt)) ?_
    sail_run
    post_plain
    ours_simp [hr.g, rax, rdx, g0, g2]
    regs_vals
    exact two _ ‹_› ..

end SailX86
