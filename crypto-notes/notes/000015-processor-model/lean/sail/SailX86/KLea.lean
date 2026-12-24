import SailX86.KRm
/-! # lea, xchg, cmov -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
theorem leaForm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x8d#8 && !(h.rm bs h.k).isReg && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .lea [.r (reg4 h.r (regF bs h.k)) h.os, .mem (h.rm bs h.k).m]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases hm'
  cases w
  all_goals
    k_sem []
    ours_simp
    sail_run [hc.long, p, md] using [sc] until [modrm_rm]
    refine modrm_lea (sym := sym) hR (fun _ => 0) (by sail_inv) (by sail_inv) (by sail_inv) (by simp only [sail_simp, seval, p]) (by simp only [sail_simp, rel]) rfl rfl (by omega)
      fun mref bb dd hE => ?_
    unfold behind
    sail_run [hE]
    post_plain
    exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [])
theorem sem_xchg {n g w : Nat} (hw : w = 32 ∨ w = 64) (h : semS .xchg [.r n w, .r g w] = some μ) : μ = { sets := [setReg n w (.reg g), setReg g w (.reg n)] } := by
  have : semS .xchg [.r n w, .r g w] = if w != w || w < 32 || 16 ≤ n || 16 ≤ g || (n == 0 && g == 0) then none else some { sets := [setReg n w (.reg g), setReg g w (.reg n)] } := by
    rcases hw with rfl | rfl <;> cases n <;> cases g <;> rfl
  rw [this] at h; split at h <;> cases h; rfl
theorem xchgReg (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x87#8 && (h.rm bs h.k).isReg && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .xchg [(h.rm bs h.k).op h.os, .r (reg4 h.r (regF bs h.k)) h.os]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases hm'
  generalize hn : reg4 b _ = n at h1
  generalize hg : reg4 r _ = g at h1
  have n16 : n < 16 := hn ▸ reg4_lt ..
  have g16 : g < 16 := hg ▸ reg4_lt ..
  cases w
  all_goals
    simp only [sem_sI, Rm.op, if_true, if_false, Bool.false_eq_true] at h1
    obtain rfl := sem_xchg (by decide) h1
    simp only [setReg, show ¬ 16 ≤ n by omega, show ¬ 16 ≤ g by omega, seval, if_false, E.trunc, if_true]
    ours_simp
    sail_run [hc.long, p, md, hn, hg] using [sc]
    post_plain
    exact Regs.setG (Regs.setG (by sail_inv) n16 (by val_simp [hr.g _ g16])) g16 (by val_simp [hr.g _ n16])
theorem k_blend (a b : BitVec n) (c : BitVec 1) : blend a b c = if c = 1#1 then b else a := by
  rcases bv1 c with rfl | rfl <;> ext i hi <;> simp [blend, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, compl_eq, hi]
theorem k_wide1 (c : BitVec 1) : (c.setWidth 64 = 0#64) = ¬ c = 1#1 := by revert c; decide
set_option hygiene false in
macro "k_cc" : tactic => `(tactic| rcases k_cases c0 c1 c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [seval] at o)
theorem cmovForm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && (bs.getD h.k 0#8).toNat / 16 == 4 && ccOk ((bs.getD h.k 0#8).toNat % 16) && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (sI (.cmov (ccOf ((bs.getD h.k 0#8).toNat % 16))) [.r (reg4 h.r (regF bs (h.k + 1))) h.os, (h.rm bs (h.k + 1)).op h.os]) := by
  unfold ccOk at ok
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ho⟩, c1, c2⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  obtain ⟨cc, hcc, c0⟩ : ∃ cc, (bs.getD k 0#8).toNat = 64 + cc ∧ cc < 16 := ⟨(bs.getD k 0#8).toNat % 16, by omega, by omega⟩
  rw [hcc, show (64 + cc) % 16 = cc by omega] at c1 c2 ⊢
  have o : bs.getD k 0#8 = BitVec.ofNat 8 (64 + cc) := BitVec.eq_of_toNat_eq (by rw [hcc]; simp; omega)
  k_open
  k_cc <;> rm_cases <;> cases w
  all_goals
    k_sem [Option.isNone_some]
    open_access
    sail_run [hc.long, p, o] using [sc] until [fetch_modrm]
    run_rm []
    post_plain
    refine Regs.setG (by sail_inv) (reg4_lt ..) ?_
    simp only [k_holds hr c0 c1 c2, k_blend, hr.g _ (reg4_lt ..)]
    generalize ccVal _ _ _ _ _ = v
    rcases bv1 v with rfl | rfl <;> val_simp []

end SailX86
