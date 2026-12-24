import SailX86.Flags
/-! # mov between registers and memory -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem movLoad (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x8b#8 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .mov [.r (reg4 h.r (regF bs h.k)) h.os, (h.rm bs h.k).op h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases w
  all_goals
    rw [sem_sI] at h1; x86_sem [Rm.op, reg4_lt, show ¬ 16 ≤ _ from Nat.not_le.2 hd] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm]
    run_rm []
    post_plain
    exact Regs.setG (by sail_inv) hd (by val_simp [hr.g _ (reg4_lt ..)])
theorem movStore (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x89#8 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .mov [(h.rm bs h.k).op h.os, .r (reg4 h.r (regF bs h.k)) h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases w
  all_goals
    rw [sem_sI] at h1; x86_sem [Rm.op, reg4_lt, show ∀ a b, ¬ 16 ≤ reg4 a b from fun _ _ => Nat.not_le.2 (reg4_lt ..)] at h1
    subst h1
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm]
    run_rm []
    first
    | post_plain; exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [hr.g _ (reg4_lt ..)])
    | post_store
      · exact bytes_one (by omega) (by val_simp [hr.g _ hd])
      · sail_inv

end SailX86
