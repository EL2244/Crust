import SailX86.Top
/-! # Prefixes and operands -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
theorem bv1 (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
macro_rules | `(tactic| sail_side) => `(tactic| decide)
theorem bv2 (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by revert x; decide
theorem bv3 (x : BitVec 3) : x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by revert x; decide
theorem reg4_lt (h l) : reg4 h l < 16 := (h ++ l).isLt
@[sail_simp] theorem reg4_eq (h : BitVec 1) (l : BitVec 3) : (@HAppend.hAppend _ _ (no_index (BitVec (1 + 3))) _ h l).toNat = reg4 h l := rfl
macro_rules | `(tactic| sail_side) => `(tactic| exact reg4_lt _ _)

@[reducible] def _root_.Isa.X86.Dec.Hd.pfx (h : Hd) : Prefixes :=
  { default_prefixes () with has_opsize := h.o66, has_repne := h.f2, has_rep := h.f3, has_rex := h.rex, rex_w := h.w, rex_r := h.r, rex_x := h.x, rex_b := h.b }
theorem rex_ne {v : Nat} (h : 64 ≤ v ∧ v ≤ 79) : v ≠ 240 ∧ v ≠ 242 ∧ v ≠ 243 ∧ v ≠ 38 ∧ v ≠ 46 ∧ v ≠ 54 ∧ v ≠ 62 ∧ v ≠ 100 ∧ v ≠ 101 ∧ v ≠ 102 ∧ v ≠ 103 := by omega
theorem scan_spec (H : hd bs = some h) (hs : Sys T σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc) :
    scan_prefixes () σ = .ok (h.pfx, h.op) (set σ decode_pos (pc + BitVec.ofNat 64 h.k)) ∧ h.k ≤ bs.length ∧ 0 < h.k := by
  have hc := hs.toCfg
  simp only [hd, hdRex] at H
  repeat' split at H
  all_goals first | cases H | skip
  all_goals
    rename_i a b
    simp only [seval] at *
    obtain ⟨b, l⟩ := b; unfold plainOp at b
    try have n := rex_ne a
    refine ⟨WP.eq ?_, l, by simp⟩
    sail_run! [p, hc.long, *]
    all_goals first | omega | exact ⟨rfl, by simp only [set_set, sail_simp, seval, p]⟩ | exact ⟨rfl, rfl⟩

/-! ## ModRM at the place k -/

theorem rmo_reg (h : rmo x b bs k N = ⟨true, n, m, fin⟩) :
    (bs.getD k 0#8).extractLsb' 6 2 = 3#2 ∧ n = reg4 b ((bs.getD k 0#8).extractLsb' 0 3) ∧ fin = k + 1 ∧ m.bcast = false := by
  simp only [rmo] at h; repeat' split at h
  all_goals cases h
  exact ⟨‹_›, rfl, rfl, rfl⟩
theorem rmo_mem (h : rmo x b bs k N = ⟨false, n, m, fin⟩) : (bs.getD k 0#8).extractLsb' 6 2 ≠ 3#2 ∧ k < fin ∧ m.bcast = false := by
  simp only [rmo] at h; repeat' split at h
  all_goals cases h
  all_goals exact ⟨‹_›, by omega, rfl⟩
theorem mul_pow (x : W) : x * 2#64 = x <<< 1 ∧ x * 4#64 = x <<< 2 ∧ x * 8#64 = x <<< 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp [Nat.shiftLeft_eq]
theorem scaled (d : Byte) (N : Nat) : get_slice_int 64 (d.toInt * N) 0 = d.signExtend 64 * BitVec.ofNat 64 N := by
  have : get_slice_int 64 (d.toInt * N) 0 = BitVec.ofInt 64 (d.toInt * N) := by
    ext j hj; simp only [get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]; exact getLsbD_ofInt _ hj (by omega)
  rw [this, BitVec.ofInt_mul, BitVec.ofInt_natCast]; rfl
/-- the state behind a memory operand -/
abbrev behind (σ : St) (pos : W) (bb : Bool) (d : W) : St := set (set (set σ decode_pos pos) rip_rel_pending bb) rip_rel_disp d
set_option hygiene false in
macro "modrm_proof" : tactic => `(tactic| (
  have hc := h.toCfg; have t := hc.toTotal; have len := c.1.1
  have g (u v) : reg (reg4 u v) = G σ (reg4 u v) := R.g _ (reg4_lt ..)
  have e0 (pos) : behind σ pos false (get σ rip_rel_disp) = set σ decode_pos pos := by
    have a : set (set σ decode_pos pos) rip_rel_pending false = set σ decode_pos pos := by
      have := set_get (t.set decode_pos pos) rip_rel_pending; simp only [getSet, rel] at this; exact this
    have := set_get (t.set decode_pos pos) rip_rel_disp; simp only [getSet] at this; rw [behind, a, this]
  have e1 : σ = set σ decode_pos (pc + BitVec.ofNat 64 (k + 1)) := by rw [← p, set_get t]
  have fin1 {seg x τ} (h1 : seg ≠ 4 ∧ seg ≠ 5) (h2 : x = m.addr.eval sym nx reg ld) (h3 : τ = set σ decode_pos (pc + BitVec.ofNat 64 fin)) : Q (.RM_mem { seg, addr := x }) τ := by
    rw [h3, ← e0]; exact q _ _ _ h1 h2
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
    refine q ⟨_, _⟩ true _ sg3 ?_; rw [if_pos rfl]; rfl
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
/-- names the symbols and the next address for the lemmas below -/
structure At (sym : Sym → W) (nx : W) : Prop
section
variable {pfx : Prefixes} {k N fin : Nat} {m : MemOp} {sym : Sym → W} {nx : W}
theorem modrm_mem (H : rmo pfx.rex_x pfx.rex_b bs k 1 = ⟨false, n, m, fin⟩) (_ : At sym nx) (ld)
    (h : Sys T σ) (R : Regs reg σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc + BitVec.ofNat 64 (k + 1)) (rel : get σ rip_rel_pending = false)
    (a : pfx.has_adsize = 0#1) (s : pfx.seg_override = none) (hl : fin ≤ bs.length)
    (q : ∀ (r : MemRef) bb d, r.seg ≠ 4 ∧ r.seg ≠ 5 → (if bb = true then nx + d else r.addr) = m.addr.eval sym nx reg ld → Q (.RM_mem r) (behind σ (pc + BitVec.ofNat 64 fin) bb d)) :
    WP (modrm_rm (bs.getD k 0#8) pfx) σ Q F := by modrm_proof
theorem modrm_mem_evex (H : rmo pfx.rex_x pfx.rex_b bs k N = ⟨false, n, m, fin⟩) (_ : At sym nx) (ld)
    (h : Sys T σ) (R : Regs reg σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc + BitVec.ofNat 64 (k + 1)) (rel : get σ rip_rel_pending = false)
    (a : pfx.has_adsize = 0#1) (s : pfx.seg_override = none) (hl : fin ≤ bs.length)
    (q : ∀ (r : MemRef) bb d, r.seg ≠ 4 ∧ r.seg ≠ 5 → (if bb = true then nx + d else r.addr) = m.addr.eval sym nx reg ld → Q (.RM_mem r) (behind σ (pc + BitVec.ofNat 64 fin) bb d)) :
    WP (modrm_rm_evex (bs.getD k 0#8) pfx N) σ Q F := by modrm_proof
@[sail_spec] theorem modrm_reg_spec (h : Cfg σ) (a : pfx.has_adsize = 0#1) (e : mr.extractLsb' 6 2 = 3#2) :
    modrm_rm mr pfx σ = .ok (.RM_reg ⟨reg4 pfx.rex_b (mr.extractLsb' 0 3), pfx.has_rex⟩) σ := WP.eq (by sail_run [h.long, a, e]; sail_rfl)
@[sail_spec] theorem modrm_reg_evex (h : Cfg σ) (e : mr.extractLsb' 6 2 = 3#2) :
    modrm_rm_evex mr pfx N σ = .ok (.RM_reg ⟨reg4 pfx.rex_b (mr.extractLsb' 0 3), pfx.has_rex⟩) σ := WP.eq (by sail_run [e]; sail_rfl)
end

end SailX86
