import TxidTree.TypedAnchors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)} {I : Bool} {dB : Nat}
variable {F : Fam o P Hs} {Sg Sg' : W × W → Prop} {bs : List (List (Mem W))} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)}
theorem OkT.cellP (nc : NC o.H (zero o) D) (H : OkT F Sg D I dB bs vs Z M) {z} (mz : BOkT (F.Au z.t) (F.N z.t) Sg' D dB z ∧ AnchT o P Hs D I dB bs vs z) (k) : ∃ g : W × (Po W → List (Bool × W)), k < z.c → let w := rp g.1 g.2 (z.vw k)
    (VOk o (F.at' z.t) (upH Hs (F.h z.t)) (z.x o (F.at' z.t) k) w ∧ w.shape (F.at' z.t) (upH Hs (F.h z.t)) = true ∧ callsV (F.N z.t).sc (z.x o (F.at' z.t) k) w ⊆ D ∧ w.e = z.b.x) ∧
    ∃ n ≤ z.t, n ≤ vs.length ∧ P.x n = z.b.x.toNat ∧ w.rt = r2 o P ((lvOf o bs).take n) ∧ ∃ sn, Run o P Hs (vs.take n) sn ∧ w.hr = Hs.root o sn := by
  by_cases l : k < z.c; rotate_left; exact ⟨(zero o, fun _ => []), fun a => (l a).elim⟩
  obtain ⟨B, A⟩ := mz; obtain ⟨v, s, c, e⟩ := B.v k l; obtain ⟨n, a1, a2, a3, rt, a4, an⟩ := A k l
  generalize z.vw k = w at *; generalize z.x o (F.at' z.t) k = x at *
  have lv : lvOf o (bs.take n) = (lvOf o bs).take n := map_take ..
  have c' := c; simp only [callsV, append_subset] at c'
  have cp : ∀ p ∈ w.pos, ∀ y, _ → y ∈ D := fun p mp y m => c'.1.2 (mem_flatMap.2 ⟨p, mp, m⟩)
  simp only [VWit.shape, Bool.and_eq_true, all_eq_true, beq_iff_eq] at s
  have : ∀ p : Po W, ∃ q, ({ p with path := q } : Po W).b (val o) (F.at' z.t) = p.b (val o) (F.at' z.t) ∧ (p ∈ w.pos → q.length = P.dI + P.dH ∧ climbC o DomainTagNumber.nd (p.leaf (val o) (F.at' z.t) w.rho w.e).2 q ⊆ D) ∧
      ∀ g, (g, p) ∈ x.g.zip w.pos → g.1 = true → (p.leaf (val o) (F.at' z.t) w.rho w.e).1 = true → AppendTrees.climb (nd o DomainTagNumber.nd) (p.leaf (val o) (F.at' z.t) w.rho w.e).2 q = r2 o P ((lvOf o bs).take n) := fun p => by
    by_cases u : ∃ g, (g, p) ∈ x.g.zip w.pos ∧ g.1 = true ∧ (p.leaf (val o) (F.at' z.t) w.rho w.e).1 = true
    · obtain ⟨g, m, on, lf⟩ := u; obtain ⟨a, t⟩ := v.pos _ m on
      have sp : p.sp = true := by simp only [Pos.leaf, H.noLeaf] at lf; simpa [val] using lf
      have nv : p.isV (val o) (F.at' z.t) = false := by cases q : p.isV (val o) (F.at' z.t); rfl; have := (a.kind q).1; simp only [] at this; rw [sp] at this; cases this
      have lc : (p.leaf (val o) (F.at' z.t) w.rho w.e).2 = p.cm (val o) (F.at' z.t) w.rho := by simp only [Pos.leaf, nv]; rfl
      obtain ⟨h, i, hh, hi, ei, cl, b⟩ := twin (P := F.at' z.t) (Q := P) nc rfl (H.node n) (Nat.le_trans (length_take_le' ..) H.len) (fun l m => H.room l (mem_of_mem_take (lv ▸ m))) rt t sp
        fun y m' => cp p (of_mem_zip m).2 y (by simp [m'])
      rw [lv] at hh hi ei cl b
      exact ⟨_, b, fun _ => ⟨by simp [AppendTrees.path2]; rfl, by rw [lc, ← ei]; exact H.paths n h i hh hi⟩, fun _ _ _ _ => lc ▸ cl⟩
    · exact ⟨p.path, rfl, fun m => ⟨(s.1.2 p m).1, fun y m' => cp p m y (by simp [m'])⟩, fun g a b c => (u ⟨g, a, b, c⟩).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice this
  refine ⟨(r2 o P ((lvOf o bs).take n), f), fun _ => ⟨⟨vok_rp v (fun p => (hf p).1) fun q m => (hf q.2).2.2 q.1 m, ?_, calls_rp c (fun p => (hf p).1) an fun p m => ((hf p).2.1 m).2, e⟩, n, a1, a2, a3, rfl, a4⟩⟩
  simp only [VWit.shape, rp, Bool.and_eq_true, all_eq_true, beq_iff_eq, length_map, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨⟨s.1.1, fun p m => ⟨((hf p).2.1 m).1, (s.1.2 p m).2⟩⟩, s.2⟩

/-- a PENDING form under the transaction tree cannot be blocked without a shared input, shielded or transparent (the same nonzero coin) -/
theorem OkT.noRoadblock (c : Cx o P D) (H : OkT F Sg D I dB bs vs Z M) {z} (mz : BOkT (F.Au z.t) (F.N z.t) Sg D dB z ∧ AnchT o P Hs D I dB bs vs z) {g} (mg : g ∈ z.b.pairs) {d}
    (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) (e : d.2 = g.1 ∨ d.2 = g.2) (nv : ∀ R G, ¬ F.virt (sh R G z) d.2) :
    ∃ y ∈ Z, (∃ n ∈ (F.mv z).ins, n ∈ (F.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) := by
  obtain ⟨R, G, h⟩ := H.shadow c.nc
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice (H.cellP c.nc mz); have B := mz.1
  obtain ⟨y, my, r⟩ := h.noRoadblock c (z := sh (fun k => (q k).1) (fun k => (q k).2) z) ⟨B.count, B.nodup, B.vbal, B.short, B.hd, fun k l => (hq k l).1, B.s⟩ (fun k l => (hq k l).2) mg m e (nv _ _)
  replace my := mem_map.1 my; obtain ⟨y, my, rfl⟩ := my
  refine ⟨y, my, ?_⟩
  have a : ∀ R G (z : WB W), F.mv (sh R G z) = F.mv z := fun _ _ _ => mv_sh
  rw [a, a] at r; exact r
end LedgerRules.Safe
#print axioms LedgerRules.Safe.OkT.noRoadblock
