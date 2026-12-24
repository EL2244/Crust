import SailX86.BMul
import SailX86.KBase
/-! # Bit tests, flags, imul of rax, movsxd, bswap -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem upd_bit (a : W) (k : Nat) (h : k < 64) : BitVec.updateSubrange' a k 1 0#1 = a &&& ~~~(1#64 <<< k) ∧ BitVec.updateSubrange' a k 1 (~~~a.extractLsb' k 1) = a ^^^ 1#64 <<< k := by
  constructor <;> ext i hi <;> simp only [← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_extractLsb'] <;>
    by_cases e : i = k
  · simp [e, h]
  · rw [if_neg (by omega)]; by_cases i < k <;> simp [*, show ¬ i < k → ¬ i - k = 0 by omega]
  · simp [e, h]
  · rw [if_neg (by omega)]; by_cases i < k <;> simp [*, show ¬ i < k → ¬ i - k = 0 by omega]
theorem btrc (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xba#8 && h.w && (h.rm bs (h.k + 1)).isReg && (regF bs (h.k + 1) == 6#3 || regF bs (h.k + 1) == 7#3) && bs.length == h.k + 3) = true) :
    Executes bs [] (sI (if regF bs (h.k + 1) = 6#3 then .btr else .btc) [.r (h.rm bs (h.k + 1)).n 64, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, rfl⟩, rg⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  reg_rm
  k_open
  have hd := reg4_lt b ((bs.getD (k + 1) 0#8).extractLsb' 0 3)
  generalize hc8 : bs.getD (k + 2) 0#8 = c8 at *
  have e : (c8.extractLsb' 0 6).toNat = c8.toNat % 64 := by simp
  rcases dg with dg | dg
  all_goals
    rw [sem_sI] at h1; simp only [dg, seval, if_true, if_false] at h1
    x86_sem [bitTest, countBits, reg4_lt, not16] at h1
    subst h1
    open_access
    sail_run [hc.long, p, o] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, hc8, tm]
    post_plain
    ours_simp [hr.g]
    regs_vals <;> simp (disch := omega) only [op_shr, op_shl, bt_bit, slice_wide, slice_slice, Nat.add_zero, Nat.zero_add, e, upd_bit]
theorem btMem (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xba#8 && h.w && !(h.rm bs (h.k + 1)).isReg && regF bs (h.k + 1) == 4#3 && bs.length == (h.rm bs (h.k + 1)).fin + 1) = true) :
    Executes bs [] (sI .bt [(h.rm bs (h.k + 1)).op 64, .imm ((bs.getD (h.rm bs (h.k + 1)).fin 0#8).setWidth 64)]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, rfl⟩, hm'⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  generalize hc8 : bs.getD fin 0#8 = c8 at *
  have e : (c8.extractLsb' 0 6).toNat = c8.toNat % 64 := by simp
  k_sem [bitTest, countBits]
  open_access
  sail_run [hc.long, p, o] using [sc] until [fetch_modrm_raw]
  run_rm [dg, hc8, tm]
  post_plain
  try ours_simp [hr.g]
  regs_vals <;> simp (disch := omega) only [op_shr, op_shl, bt_bit, slice_wide, slice_slice, Nat.add_zero, Nat.zero_add, Nat.mul_zero, e]
theorem btReg (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xa3#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (sI .bt [.r (h.rm bs (h.k + 1)).n h.os, .r (reg4 h.r (regF bs (h.k + 1))) h.os]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, rg⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  reg_rm
  k_open
  have e (y : W) : ((y.setWidth 32).toNat.cast : Int).tmod 32 = ((y.extractLsb' 0 5).toNat : Int) ∧ (y.toNat.cast : Int).tmod 64 = ((y.extractLsb' 0 6).toNat : Int) := by
    constructor <;> rw [Int.tmod_eq_emod_of_nonneg (by omega)] <;> simp <;> omega
  cases w
  all_goals
    k_sem [bitTest, countBits]
    open_access
    sail_run [hc.long, p, o, md, e] using [sc]
    post_plain
    ours_simp [hr.g]
    regs_vals <;> simp (disch := omega) only [op_shr, op_shl, bt_bit, slice_wide, slice_slice, Nat.add_zero, Nat.zero_add, tr]
theorem flagOps (bs h) (H : hd bs = some h) (ok : (h.plain && (h.op == 0xf5#8 || h.op == 0xf8#8 || h.op == 0xf9#8) && bs.length == h.k) = true) :
    Executes bs [] (sI (if h.op = 0xf5#8 then .cmc else if h.op = 0xf8#8 then .clc else .stc) []) := by
  k_hd
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o⟩, hl⟩ := ok
  k_open
  rcases o with (rfl | rfl) | rfl
  all_goals
    cases h1
    ours_simp [X86.flagNot]
    sail_run [hc.long, p] using [sc]
    post_plain
    refine Regs.setCF (by sail_inv) ?_
  · rw [hr.cf]; generalize (get σ CF : BitVec 1) = c; revert c; decide
  · rfl
  · rfl
theorem cqoF (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x99#8 && h.w && bs.length == h.k) = true) :
    Executes bs [] (sI .cqo []) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  k_open
  cases h1
  ours_simp [rax, rdx]
  sail_run [hc.long, p] using [sc]
  post_plain
  refine Regs.setG (by sail_inv) (by decide) ?_
  rw [sar_nat _ 63 (by decide), hr.g 0 (by decide), ← sign_fill (n := 64) _ (.inr rfl)]
theorem imulOne (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xf7#8 && h.w && regF bs h.k == 5#3 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .imul [(h.rm bs h.k).op 64]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  have g0 := hr.g 0 (by decide)
  rm_cases
  all_goals
    k_sem [imulOverflow, X86.flagNot, rax, rdx]
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    run_rm [dg, trunc_int]
    post_plain
    try ours_simp [hr.g, op_mul]
    regs_vals <;> simp only [slice_zero, BitVec.setWidth_eq, seval, g0] <;> first | exact ovf64 .. | (rw [upd_ite, upd_ite, hr.g _ hn, hi_int, setWidth_ofInt _ (by decide), imul_lo]; rfl)
theorem movsxd (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x63#8 && h.w && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .movsx [.r (reg4 h.r (regF bs h.k)) 64, (h.rm bs h.k).op 32]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases
  all_goals
    k_sem []
    open_access
    sail_run [hc.long, p] using [sc] until [fetch_modrm]
    run_rm []
    post_plain
    exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [hr.g _ (reg4_lt ..), BitVec.setWidth_setWidth_of_le])

end SailX86
