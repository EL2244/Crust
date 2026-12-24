import SailX86.KBase
/-! # The address that lea takes from ModRM -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option hygiene false in
macro "k_lea_proof" : tactic => `(tactic| (
  have hc := h.toCfg; have t := hc.toTotal; have len := c.1.1
  have g (u v) : reg (reg4 u v) = G σ (reg4 u v) := R.g _ (reg4_lt ..)
  have e0 (pos) : behind σ pos false (get σ rip_rel_disp) = set σ decode_pos pos := by
    have a : set (set σ decode_pos pos) rip_rel_pending false = set σ decode_pos pos := by
      have := set_get (t.set decode_pos pos) rip_rel_pending; simp only [getSet, rel] at this; exact this
    have := set_get (t.set decode_pos pos) rip_rel_disp; simp only [getSet] at this; rw [behind, a, this]
  have e1 : σ = set σ decode_pos (pc + BitVec.ofNat 64 (k + 1)) := by rw [← p, set_get t]
  have fin1 {seg x τ} (h1 : seg ≠ 4 ∧ seg ≠ 5) (h2 : x = m.addr.eval sym (pc + BitVec.ofNat 64 fin) reg ld) (h3 : τ = set σ decode_pos (pc + BitVec.ofNat 64 fin)) : Q (.RM_mem { seg, addr := x }) τ := by
    rw [h3, ← e0]; exact q _ _ _ h2
  have sg (c : Prop) [Decidable c] : resolve_seg pfx (if c then 2 else 3) ≠ 4 ∧ resolve_seg pfx (if c then 2 else 3) ≠ 5 := by split <;> simp [resolve_seg, s]
  have sg3 : resolve_seg pfx 3 ≠ 4 ∧ resolve_seg pfx 3 ≠ 5 := by simp [resolve_seg, s]
  generalize hmr : bs.getD k 0#8 = mr at *
  generalize hs : bs.getD (k + 1) 0#8 = sib at *
  simp only [rmo, hmr, hs] at H
  split at H; · cases H
  split at H
  · rename_i hh; obtain ⟨h0, h5⟩ := hh
    cases H
    sail_run [hc.long, a, s, p, h0, h5]
    simp only [p, sail_simp, seval]
    refine q ⟨_, _⟩ true _ ?_; exact (BitVec.and_allOnes).trans ((BitVec.add_assoc ..).symm.trans rfl)
  clear q
  split at H
  · rename_i h3 h05 h4
    by_cases nb : sib.extractLsb' 0 3 = 5#3 <;> by_cases ni : sib.extractLsb' 3 3 = 4#3 ∧ pfx.rex_x = 0#1 <;>
    rcases bv2 (mr.extractLsb' 6 2) with md | md | md | md <;> (try exact absurd md h3) <;> rcases bv2 (sib.extractLsb' 6 2) with sc | sc | sc | sc <;>
    simp only [md, nb, ni, sc, dispLen, disp, sail_simp, seval] at H <;> cases H <;>
    sail_run! [hc.long, a, s, p, h4, md, hs, nb, ni, sc, base_default_seg, scaled] <;>
    refine fin1 (by first | exact sg _ | exact sg3) ?_ ?_ <;>
    simp only [MemOp.addr, ours, Op.eval, g, mul_pow, set_set, p, BitVec.mul_one, sail_simp, seval] <;> ac_rfl
  · rename_i h3 h05 h4
    rcases bv2 (mr.extractLsb' 6 2) with md | md | md | md <;> (try exact absurd md h3) <;> simp only [md, dispLen, disp, hs, sail_simp, seval] at H h05 <;> cases H <;>
    sail_run! [hc.long, a, s, p, h4, h05, md, hs, base_default_seg, scaled] <;>
    refine fin1 (by first | exact sg _ | exact sg3) ?_ ?_ <;> first | exact e1 | simp only [MemOp.addr, ours, g, set_set, p, BitVec.mul_one, sail_simp, seval]))
theorem modrm_lea {pfx : Prefixes} {k fin : Nat} {m : MemOp} {sym : Sym → W} (H : rmo pfx.rex_x pfx.rex_b bs k 1 = ⟨false, n, m, fin⟩)
    (ld)
    (h : Sys T σ) (R : Regs reg σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc + BitVec.ofNat 64 (k + 1)) (rel : get σ rip_rel_pending = false)
    (a : pfx.has_adsize = 0#1) (s : pfx.seg_override = none) (hl : fin ≤ bs.length)
    (q : ∀ (r : MemRef) bb d, r.addr = m.addr.eval sym (pc + BitVec.ofNat 64 fin) reg ld → Q (.RM_mem r) (behind σ (pc + BitVec.ofNat 64 fin) bb d)) :
    WP (modrm_rm (bs.getD k 0#8) pfx) σ Q F := by unfold modrm_rm; k_lea_proof

end SailX86
