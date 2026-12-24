import SailX86.BMul
/-! # rol by a constant; shl, shr, rol by cl -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem rotl_eq (a : BitVec w) (n : Nat) : rotl a n = a <<< n ||| a >>> (w - n) := by
  unfold rotl; simp only [Sail.shiftl, Sail.shiftr, Sail.BitVec.length, show ((w : Int) - n).toNat = w - n by omega]
theorem tmod_small (n : Nat) : (n < 32 → ((n : Int).tmod 32).toNat = n) ∧ (n < 64 → ((n : Int).tmod 64).toNat = n) := by
  constructor <;> intro h <;> rw [Int.tmod_eq_of_lt (by omega) (by omega)] <;> rfl
theorem rol_cf (a : BitVec w) (n : Nat) (h0 : 0 < n) (h : n < w) : (a <<< n ||| a >>> (w - n)).extractLsb' 0 1 = a.extractLsb' (w - n) 1 := by
  ext i hi; obtain rfl : i = 0 := by omega
  simp [← BitVec.getLsbD_eq_getElem, h0]
theorem rol_cf1 : (∀ a : BitVec 32, (a <<< 1 ||| a >>> 31).extractLsb' 0 1 = a.extractLsb' 31 1) ∧ ∀ a : W, (a <<< 1 ||| a >>> 63).extractLsb' 0 1 = a.extractLsb' 63 1 :=
  ⟨fun a => rol_cf a 1 (by omega) (by omega), fun a => rol_cf a 1 (by omega) (by omega)⟩
theorem nar_or (a b : W) : (a ||| b).setWidth 32 = a.setWidth 32 ||| b.setWidth 32 := BitVec.setWidth_or
theorem rolImm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xc1#8 && (h.rm bs h.k).isReg && regF bs h.k == 0#3 && decide (0 < (bs.getD (h.k + 1) 0#8).toNat % h.os) && bs.length == h.k + 2) = true) :
    Executes bs [] (sI .rol [.r (h.rm bs h.k).n h.os, .imm ((bs.getD (h.k + 1) 0#8).setWidth 64)]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, dg⟩, n0⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  generalize hc8 : bs.getD (k + 1) 0#8 = c8 at *
  count_cases
  all_goals by_cases n1 : cn = 1
  all_goals
    rw [sem_sI] at h1
    x86_sem [shift, shiftImm, b8, cb, hn.e, reg4_lt, not16, show cn ≠ 0 by omega, show ¬ 64 ≤ cn by omega, show 32 ≤ cn ↔ ¬ cn < 32 by omega, lt, n1, Shift.value] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, hc8, tm, hn.e, C.a1, C.a2, n1, tmod_small, rotl_eq, rol_cf, rol_cf1]
    post_plain
    ours_simp [hr.g]
    regs_vals <;> b_vals [nar_or]
theorem blend_cnt (a r : BitVec w) (n : Nat) (h : n < 64) (e : n = 0 → r = a) : blend a r (~~~zb (to_bits (l := 6) n)) = r := by
  by_cases z : n = 0
  · rw [e z, z, show ~~~zb (to_bits (l := 6) 0) = 0#1 by decide +kernel, blend_zero]
  · rw [(cnt (by omega) h).a1]; exact blend_one ..
theorem cl_cnt (σ : St) : (((get σ GPR)[1]! : W).extractLsb' 0 8).toNat % 64 = ((G σ 1).extractLsb' 0 6).toNat ∧ (((get σ GPR)[1]! : W).extractLsb' 0 8).toNat % 32 = ((G σ 1).extractLsb' 0 5).toNat := by
  unfold G; simp
theorem cnt_pos : ∀ n : Nat, n < 64 → 1 ≤ ((n : Int) + ((zb (to_bits (l := 6) n)).toNat : Nat)).toNat := by decide +kernel
theorem op_rol (a : W) (b : BitVec 6) : Op.eval .rol a (b.setWidth 64) c = a <<< b.toNat ||| a >>> (64 - b.toNat) := by
  have := b.isLt
  simp only [Op.eval, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 64 by omega), BitVec.rotateLeft, BitVec.rotateLeftAux]
theorem shiftCl' (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xd3#8 && (h.rm bs h.k).isReg && (regF bs h.k == 4#3 || regF bs h.k == 5#3 || regF bs h.k == 0#3 && h.w) && bs.length == h.k + 1) = true) :
    Executes bs [] (sI (if regF bs h.k = 0#3 then .rol else shMn (regF bs h.k)) [.r (h.rm bs h.k).n h.os, .r 1 8]) := by
  leg_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, dg⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  have l5 := ((G σ 1).extractLsb' 0 5).isLt; have l6 := ((G σ 1).extractLsb' 0 6).isLt
  rcases dg with (dg | dg) | ⟨dg, rfl⟩ <;> try cases w
  all_goals
    rw [sem_sI] at h1; simp only [dg, shMn, seval, if_true, if_false] at h1
    x86_sem [shift, shiftCl, reg4_lt, not16, Shift.varValue, countBits] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, tm, tmod_small, rotl_eq]
    post_plain
    ours_simp [hr.g, rcx]
    regs_vals
    rw [blend_cnt _ _ _ (by omega) (fun e => by rw [e]; first | rfl | simp [BitVec.ushiftRight_eq_zero])]
    first | rw [(cl_cnt σ).1] | rw [(cl_cnt σ).2]
    simp (disch := omega) only [op_shl, op_shr, op_rol, hr.g 1 (by decide), tr]
    try simp only [slice_zero, nar_shl, nar_shr]
    all_goals exact decide_eq_true (cnt_pos _ (by omega))

end SailX86
