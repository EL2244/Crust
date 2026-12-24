import FeeChannel.ListAdvice
/-! One reading a note, and who spends a baton. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {au vr : W} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs}
  {Z : List (WB W)} {M} {ms : Ms W} {z : WB W} {q : SReq W} {a : Arch W (Hs.S W)} {ch : List (Blk W)} {g g' : GoF W} {ys : List (PyF W)}
variable (o X) in
def gotC (g : GoF W) : List (Safe.Call W) := [(DomainTagNumber.fr, [kn o g.l g.psi, X.fp o g.l.pk g.l.dg, o.num g.bx.1, o.H DomainTagNumber.stx g.bx.2]), (DomainTagNumber.fword, [g.l.K, o.num (3 : Nat), g.psi]),
  (DomainTagNumber.stx, g.bx.2), (DomainTagNumber.ff, [X.par o, g.l.pk, g.l.dg])] ++ Safe.noteC o (X.note o g)
/-- ONE READING: cm fixes address, K, pad, value, x and text (not o, which the memo carries) -/
theorem one_reading (c : Cx o P D) (k : gotC o X g ⊆ D) (k' : gotC o X g' ⊆ D) (l : g.bx.1 < 2 ^ 256) (l' : g'.bx.1 < 2 ^ 256) (e : X.cm o g = X.cm o g') :
    g.l.pk = g'.l.pk ∧ g.l.dg = g'.l.dg ∧ g.l.K = g'.l.K ∧ g.psi = g'.psi ∧ g.bx = g'.bx := by
  simp only [gotC, cons_append, nil_append, cons_subset] at k k'
  have n := c.note k.2.2.2.2 k'.2.2.2.2 e
  have r := (c.nc.args k.1 k'.1 (congrArg Note.rcm n)).2
  simp only [cons.injEq, and_true] at r
  have f := (c.nc.args k.2.2.2.1 k'.2.2.2.1 r.2.1).2
  simp only [cons.injEq, and_true, true_and] at f
  exact ⟨f.1, f.2, (cons.inj (c.nc.args k.2.1 k'.2.1 r.1).2).1, congrArg Note.psi n, Prod.ext (c.num _ _ l l' r.2.2.1) (c.nc.args k.2.2.1 k'.2.2.1 r.2.2.2).2⟩
/-- one line per output and fee note of the request -/
theorem chk_len (on : ∀ c, P.off c = false) {ls} (h : X.chk o P ys au vr q = some ls) : ls.length = (q.paid o P).length := by
  obtain ⟨_, _, _, a, _, _, _, rfl⟩ := chk_some on h
  simp [SReq.paid, a, ← outsAt_fst (P := P) q]
/-- NO VOID: a body that files the nullifier of a baton on the link of (au, vr) carries a signature of au, and each run on it showed the baton -/
theorem baton_signed (c : Cx o P D) (H : Fm.Ok Sg D lv vs Z M) (mz : z ∈ Z) {A J} (el : g.l = X.lnk o au vr g.l.pk g.l.dg) (kc : keyC o (X.batK o au vr g) ⊆ D)
    (k : nfsC o (Fm.N 0).nfC J (mkA o X g A) ⊆ D) (l : z.t / P.E < J) (u : files o P Hs (X.mkB o P g A) (z.t, z.b) = true) :
    ∃ lo hi : U, Sg (au, msgOf (val o) P (z.b.m o P) lo hi) ∧ ∀ au' q ks, Dev o P D au' q ks → q.tau = none → q.msg o P = msgOf (val o) P (z.b.m o P) lo hi →
      au' = au ∧ ∃ w, bat o g.l (X.cm o g) g.x A w ∈ q.acts true := by
  obtain ⟨w, mw, e⟩ := mem_map.1 (contains_iff_mem.1 u)
  simp only [mkB, mkOf, Safe.u_on c.ok.on] at e
  obtain ⟨b, mb, _, v⟩ := H.shows c mz (k (.head _)) (fun _ v => k (.tail _ (mem_flatMap.2 ⟨_, mem_range.2 l, v⟩))) mw (by split at e; exact .inl e.symm; exact .inr e.symm)
  simp only [mkA, cons.injEq, and_true] at v
  have n : b.note o P = bat o g.l (X.cm o g) g.x A b.p.v := by simp only [AP.note, bat, (sp_eq (o := o) c.ok.on (mem_filter.1 mb).2 b.rho).1, v.1, v.2.1, v.2.2.1, v.2.2.2]
  obtain ⟨_, _, lo, hi, _, s, r⟩ := Fam.authority (K := X.batK o au vr g) c (H.body z mz).1 mb kc (by
    rw [n, PK.pk, Safe.u_on c.ok.on]; exact congrArg (o.H DomainTagNumber.pk [·, _]) (congrArg Lnk.h el))
  exact ⟨lo, hi, s, fun au' q ks d t e => let ⟨a, _, b, _⟩ := r au' q ks d t e; ⟨a, _, n ▸ b⟩⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.one_reading
#print axioms LedgerRules.ChainCircuits.FeePay.baton_signed
