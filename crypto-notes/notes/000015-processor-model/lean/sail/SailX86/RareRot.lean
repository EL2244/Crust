import SailX86.BMul
import SailX86.KBase
/-! # bswap, rotations -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem lsb_app (x : BitVec n) (y : BitVec m) (i : Nat) : @BitVec.getLsbD (no_index (n + m)) (@HAppend.hAppend _ _ (no_index (BitVec (n + m))) _ x y) i = if i < m then y.getLsbD i else x.getLsbD (i - m) :=
  BitVec.getLsbD_append
macro "bits64" : tactic => `(tactic| (
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', lsb_app, BitVec.getLsbD_zero, BitVec.getLsbD_xor]
  iterate 64 (rcases i with _ | i; · simp (disch := omega) [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_of_ge])
  omega))
theorem swap64 (x : W) : (x.extractLsb' 56 8).setWidth 64 <<< 0 ||| ((x.extractLsb' 48 8).setWidth 64 <<< 8 ||| ((x.extractLsb' 40 8).setWidth 64 <<< 16 ||| ((x.extractLsb' 32 8).setWidth 64 <<< 24 |||
    ((x.extractLsb' 24 8).setWidth 64 <<< 32 ||| ((x.extractLsb' 16 8).setWidth 64 <<< 40 ||| ((x.extractLsb' 8 8).setWidth 64 <<< 48 ||| ((x.extractLsb' 0 8).setWidth 64 <<< 56 ||| 0#64))))))) = bswap x := by
  show _ = (BitVec.append (x.extractLsb' 0 8) (BitVec.append (x.extractLsb' 8 8) (BitVec.append (x.extractLsb' 16 8) (BitVec.append (x.extractLsb' 24 8) (BitVec.append (x.extractLsb' 32 8) (BitVec.append (x.extractLsb' 40 8) (BitVec.append (x.extractLsb' 48 8) (x.extractLsb' 56 8))))))))
  simp only [BitVec.append_eq]
  bits64
theorem swap32 (x y : W) (e : y = (x.extractLsb' 0 32).setWidth 64) : (((y.extractLsb' 24 8).setWidth 64 <<< 0 ||| ((y.extractLsb' 16 8).setWidth 64 <<< 8 ||| ((y.extractLsb' 8 8).setWidth 64 <<< 16 |||
    ((y.extractLsb' 0 8).setWidth 64 <<< 24 ||| 0#64)))).extractLsb' 0 32).setWidth 64 = (bswap (x.setWidth 32)).setWidth 64 := by
  subst e
  show _ = (BitVec.append ((x.setWidth 32).extractLsb' 0 8) (BitVec.append ((x.setWidth 32).extractLsb' 8 8) (BitVec.append ((x.setWidth 32).extractLsb' 16 8) ((x.setWidth 32).extractLsb' 24 8)))).setWidth 64
  simp only [BitVec.append_eq]
  bits64
theorem bswapF (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && (bs.getD h.k 0#8).extractLsb' 3 5 == 0x19#5 && bs.length == h.k + 1) = true) :
    Executes bs [] (sI .bswap [.r (reg4 h.b (rmF bs h.k)) h.os]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ho⟩, hl⟩ := ok
  have : ∀ op : Byte, op.extractLsb' 3 5 = 0x19#5 → op = 0xc8#8 ∨ op = 0xc9#8 ∨ op = 0xca#8 ∨ op = 0xcb#8 ∨ op = 0xcc#8 ∨ op = 0xcd#8 ∨ op = 0xce#8 ∨ op = 0xcf#8 := by decide
  simp only [rmF] at *
  k_open
  rcases this _ ho with o | o | o | o | o | o | o | o <;> cases w
  all_goals
    rw [o] at h1
    k_sem [swapBytes]
    open_access
    sail_run [hc.long, p, o] using [sc]
    post_plain
    refine Regs.setG (by sail_inv) (reg4_lt ..) ?_
    simp only [hr.g _ (reg4_lt ..), sail_simp]
    first | with_reducible exact swap64 _ | exact swap32 _ _ rfl
@[sail_spec] theorem wg16 {n : Nat} {v : BitVec 16} (h : Total σ) : write_gpr (os := 16) n v σ = .ok () (setG σ n (G σ n >>> 16 <<< 16 ||| v.setWidth 64)) := WP.eq (by
  have e (x : W) : BitVec.append (x.extractLsb' 16 48) v = x >>> 16 <<< 16 ||| v.setWidth 64 := by rw [BitVec.append_eq]; bits64
  sail_run; refine ⟨rfl, ?_⟩; rw [← e]; unfold setG G; rfl)
theorem rorRcr (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xd1#8 && h.w && (h.rm bs h.k).isReg && (regF bs h.k == 0#3 || regF bs h.k == 1#3 || regF bs h.k == 3#3) && bs.length == h.k + 1) = true) :
    Executes bs [] (sI (if regF bs h.k = 0#3 then .rol else if regF bs h.k = 1#3 then .ror else .rcr) [.r (h.rm bs h.k).n 64, .imm 1]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rg⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  k_open
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  rcases dg with (dg | dg) | dg
  all_goals
    rw [sem_sI] at h1; simp only [dg, seval, if_true, if_false] at h1
    x86_sem [shift, shiftImm, cb, reg4_lt, not16, Shift.value] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    sail_run [p, hc.long, md, dg, rotr, rotl]
    post_plain
    ours_simp [hr.g, hr.cf]
    regs_vals <;> (try simp only [sail_simp, seval]) <;> generalize G σ _ = y <;> (try generalize (get σ CF : BitVec 1) = c) <;> bits64
theorem rolWord (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && !h.w && h.op == 0xc1#8 && (h.rm bs h.k).isReg && regF bs h.k == 0#3 && bs.getD (h.k + 1) 0#8 == 8#8 && bs.length == h.k + 2) = true) :
    Executes bs [] (sI .rol [.r (h.rm bs h.k).n 16, .imm 8]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rg⟩, dg⟩, hc8⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  k_open
  have hd := reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3)
  k_sem [shift, shiftImm, countBits, Shift.value]
  open_access
  sail_run [hc.long] using [sc] until [fetch_modrm_raw]
  sail_run [p, hc.long, md, dg, hc8, rotl]
  post_plain
  ours_simp [hr.g]
  regs_vals <;> (try simp only [sail_simp, seval]) <;> generalize G σ _ = y <;> bits64

end SailX86
