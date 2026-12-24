import SailX86.AluTest
/-! # adcx, adox -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem adx (bs h) (H : hd bs = some h) (ok : (h.o66 != h.f3 && !h.f2 && h.w && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x38#8 && bs.getD (h.k + 1) 0#8 == 0xf6#8 && bs.length == (h.rm bs (h.k + 2)).fin) = true) :
    Executes bs [.adx] (sI (if h.o66 then .adcx else .adox) [.r (reg4 h.r (regF bs (h.k + 2))) 64, (h.rm bs (h.k + 2)).op 64]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ne, rfl⟩, rfl⟩, rfl⟩, b1⟩, b2⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs (k + 2) 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  have fa : get σ has_adx = true := F .adx (by decide)
  have hd := reg4_lt r ((bs.getD (k + 2) 0#8).extractLsb' 3 3)
  rm_cases <;> cases o66 <;> cases f3 <;> try exact absurd ne (by decide)
  all_goals
    simp only [Bool.false_eq_true, if_true, if_false] at h1
    rw [sem_sI] at h1; simp only [Rm.op, Bool.false_eq_true, if_true, if_false] at h1; x86_sem [reg4_lt, not16, Option.isNone_some] at h1
    subst h1
    open_access
    sail_run [hc.long, b1, b2, fa, p] using [sc] until [fetch_modrm]
    run_rm []
    post_plain
    ours_simp [hr.g, hr.cf, hr.of, adc_eq]
    simp only [sail_simp, seval, BitVec.setWidth_eq]
    first
    | rw [upd_comm (a := reg4 _ _) (by loc_omega)]; refine Regs.setG (Regs.setCF (by sail_inv) ?_) hd rfl
    | rw [upd_comm (a := reg4 _ _) (by loc_omega)]; refine Regs.setG (Regs.setOF (by sail_inv) ?_) hd rfl
    rw [cf_adc]; rfl

end SailX86
