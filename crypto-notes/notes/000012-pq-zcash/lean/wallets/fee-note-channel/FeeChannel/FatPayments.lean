import FeeChannel.PayerSide
/-! What needs no premise on other presses: fat payments, and what is shown as kept. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {k : Nat} {au vr : W} {bs : List (Rwf W)} {ms : Ms W} {D : List (Safe.Call W)} {Fm : Fam o P Hs}
  {Sg : W × W → Prop} {lv vs} {Z : List (WB W)} {M} {J d : Nat} {z : WB W} {q : SReq W} {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ys : List (PyF W)}
variable (o P Hs X k au vr bs ms) in
/-- Of a press and its row b; O: what reading b as own gives. The tag gives O if id != 0; b hits each held input; O has the change and a fee note shown as kept;
    a fat line is read by ovk and by the listed address with its fingerprint, unless Decaps fails on this entry's coin. -/
def Firm (b : Rwf W) (dp : Display (Note W) W) (ls : List (ChainCircuits.Shown W)) (as : List (W × W × Nat)) : Prop := let O := Ft.own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o)
  (b.2.coin ≠ 0 → O ⊆ baseH o P X au vr k bs ms) ∧ (∀ t y, RcH o P Hs X au vr k bs ms (.hld t y) → y.2 ∈ dp.ins → (X.sysH o P Hs au vr).hit (.hld t y) (vw o P X k b) = true) ∧
  (∀ n s, dp.chg = some n → ls[dp.outs.length]? = some s → s.kept = true → ∃ y, .hld b.1 (y, atFee n b.2.fee.toNat) ∈ O) ∧
  ∀ x ∈ dp.outs.zip ls, x.2.fp = zero o ∧ (∃ y, .hld b.1 (y, x.1) ∈ O) ∨ ∃ g, x.2 = X.face o (some g) ∧ x.1 = X.note o g ∧ (g.fat = true →
    { g with j := 0 } ∈ X.outgoing o P (X.ovk o vr) b.2 ∧ ∀ y ∈ as, 0 < X.q (X.ik o y.2.1) → y.2.2 < 2 ^ 128 → x.2.fp = X.fp o (full o P X y).pk (dg o (full o P X y)) →
      (b, { g with j := y.2.2 }) ∈ X.got o P Hs y.1 y.2.1 bs ∨ X.Fails (X.dk o (X.ik o y.2.1) y.2.2) (o.H DomainTagNumber.sm [X.ovk o vr, x.2.fp, x.1.cm o]))
theorem firm_any (c : Cx o P D) (L : PS.Law o X.toPS) (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch) (kr : readC o P X au vr Hs (Fm.N 0).nfC J (rows ch) ms ⊆ D)
    (lt : Lit o P Hs X ms a ch au vr) {P' Hs' chk sd cd en ln dp ls ss as} {N' : Slot o P' Hs'} (c' : Cx o P' D) (ru : Runs o P' X ys chk) (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss))
    (ea : cd.avk o d sd = au) (ev : cd.view o sd = vr) (kc : devC N'.sc au q ++ chkC o P X ys au vr q ⊆ D) (ka : as.flatMap (fun y => adrC o X (full o P X y)) ⊆ D)
    (mz : z ∈ Z) (e : q.hd.m o P = z.b.m o P) : Firm o P Hs X k au vr (rows ch) ms (z.t, z.b) dp ls as := by
  subst ea ev
  have kc := append_subset.1 kc
  have h := (H.body z mz).1
  obtain ⟨rfl, hd, s, -, m, v⟩ := pressed c c' h ru pr kc.1 kc.2 e
  have mb : (z.t, z.b) ∈ rows ch := er ▸ mem_map_of_mem mz
  unfold Firm; intro O
  have kp {y} (u : y ∈ X.kept o P _ _ z.b []) : .hld z.t y ∈ O := .tail _ (mem_map.2 ⟨.hld z.t y, mem_append_left _ (mem_map_of_mem u), rfl⟩)
  refine ⟨fun h x u => ?_, fun t y r i => ?_, fun n w u e t => ?_, fun x mx => (v.out x mx).imp (·.imp_right fun t => let ⟨_, u⟩ := v.chg c.ok.on t; ⟨_, kp u⟩) fun ⟨g, f, n, p⟩ =>
    ⟨g, f, n, fun t => ?_⟩⟩
  · obtain ⟨y, my, e⟩ := any_eq_true.1 (v.mark h)
    obtain ⟨i, ei⟩ := getElem?_of_mem my
    refine mem_append_left _ (mem_flatMap.2 ⟨(_, y, i), mem_ix.2 ⟨mb, mem_zipIdx_iff_getElem?.2 ei⟩, ?_⟩)
    rw [seedH, seedM_vw c.ok.on, ite_eq_left e]; exact mem_append_right _ u
  · obtain ⟨x', r', e⟩ | ⟨_, _, _, ⟨⟩⟩ := rcH_sound c.ok.on r
    cases x' <;> cases e
    obtain ⟨w, ma, e⟩ := mem_map.1 (s.1.inz.subset i)
    obtain ⟨_, _, pa⟩ := h.ap (mem_filter.1 ma).1
    have := mk_of c (fun _ u => kr (mem_append_right _ (mem_flatMap.2 ⟨y, (lt.hld t y r').1, mem_append_left _ u⟩))) (lt.hld t y r').2.1 (mem_filter.1 ma).2 pa.pos
      (e ▸ (note_cm (mem_filter.1 ma).2).symm)
    have f : files o P Hs (y.1.mkk o P y.2) (z.t, z.b) = true := this ▸ (files_of c H mz ma : files o P Hs (w.mkk o P) _ = true)
    exact (hit_vw c.ok.on (x := .hld t y)).trans (Bool.and_eq_true_iff.2 ⟨decide_eq_true (lt.td.above _ r' _ mb f), f⟩)
  · obtain ⟨_, _, ck, sg, rfl⟩ := press_inv pr
    obtain ⟨m', l, pa, b, f, _, _, rfl⟩ := chk_some c'.ok.on (ru _ _ _ _ ck)
    cases (hd ▸ pa : X.prs z.b.toHd = some m').symm.trans v.prs
    have cq := cx (F := Fm) c z.t
    have dv := cq.dev c' (c'.sign sg kc.1).2.2; have bl := sign_cls c'.ok.on sg
    obtain ⟨Q, rfl⟩ := c.par c'
    have ln : (q.display o P).outs.length = (l.map (X.face o)).length := by simp [SReq.display, b, ← outsAt_fst (P := { Q with off := P.off }) q]
    rw [getElem?_map, ln, getElem?_append_right (Nat.le_refl _), Nat.sub_self, show SReq.chg o { Q with off := P.off } q = some n from u] at e
    cases e
    obtain ⟨⟨⟨y, p⟩, _ | g⟩, mx, e⟩ := any_eq_true.1 (Bool.and_eq_true_iff.1 t).2; swap; cases e
    have pp := (place cq h dv hd kc.1 bl (of_mem_zip mx).1).1
    have pp : z.b.at p = some (y.cm o, y.psi) := by rw [Body.at, ite_eq_left (h.count.2.2.1 ▸ (List.getElem?_eq_some_iff.1 pp).1), pp]
    have t := (line_some c'.ok.on (f _ mx)).1
    have e := beq_iff_eq.1 e
    rw [hd] at t e
    exact ⟨_, kp ((mem_kept c.ok.on).2 ⟨m, v.prs, congrArg Note.pk e, .inl ⟨_, (congrArg z.b.at t).symm.trans pp, .inr ⟨Prod.ext rfl (congrArg (atFee · _) e),
      (congrArg Prod.fst (cons.inj (s.1.chg n u).2.2.1).1).symm⟩⟩⟩)⟩
  · obtain ⟨b, _, _, e1, e2, e3, kb, me, pr⟩ := p.fat c hd t
    refine ⟨mem_filterMap.2 ⟨_, me, t ▸ out_entry L pr (congrArg Lnk.K p.lnk.1)⟩, fun y my q0 jl ef => ?_⟩
    have ky : adrC o X (full o P X y) ⊆ D := fun _ u => ka (mem_flatMap.2 ⟨y, my, u⟩)
    rw [f] at ef ⊢; rw [n]
    have u := (c.nc.args (p.lnk.2.1 (.head _)) (ky (.tail _ (.tail _ (.head _)))) ef).2
    simp only [cons.injEq, and_true, true_and] at u
    exact (recv_entry (pkOf := fun j => (X.pub o y.1 y.2.1 j).pk o P) L pr (congrArg Lnk.K p.lnk.1) (adr_binds c kb ky e3 jl (e1.trans u.1) (e2.trans u.2)) e1 e2).imp_left
      fun r => walk_fat mb (mem_flatMap.2 ⟨_, me, mem_filterMap.2 ⟨_, mem_range.2 (Nat.mod_lt _ q0), t ▸ r⟩⟩)
/-- AT THE WALLET, one true session, any cursor and caps: if id != 0 or an input is a held note that is asked in b's epoch, all of O is held -/
theorem Firm.held {b dp ls as cap lazy up h w w'} (f : Firm o P Hs X k au vr bs ms b dp ls as) (mb : b ∈ bs) (e : Exact o P Hs X au vr k cap bs ms lazy up h w w') (l : w.h ≤ h)
    (i : b.2.coin ≠ 0 ∨ ∃ t y, .hld t y ∈ w'.S ∧ y.2 ∈ dp.ins ∧ lazy (.hld t y) (b.1 / P.E) = false ∧ b.1 / P.E < up (.hld t y)) :
    Ft.own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o) ⊆ w'.S := fun _ u => i.elim (fun i => e.base (mem_append_right _ (f.1 i u))) fun ⟨t, y, m, i, n, p⟩ =>
  (e.step _ m b mb (f.2.1 t y (e.tru _ m) i) (.inr ((Nat.lt_or_ge _ _).imp_right fun c => ⟨by omega, p, fun z => by rw [n] at z; cases z⟩))).2
    (show _ ∈ (X.ownM o P au vr _).getD [] by rw [ownM_vw]; exact u)
variable (X Fm d ms) in
def firmC (x : Pf W) (bl : List (Blk W)) (as : List (W × W × Nat)) : List (Safe.Call W) := x.calls X Fm d ++ as.flatMap (fun y => adrC o X (full o P X y)) ++
  readC o P X (x.1.c.avk o d x.1.sd) (x.1.c.view o x.1.sd) Hs (Fm.N 0).nfC (bl.length / P.E + 1) (rows bl) ms
theorem firm_wit {ch : List (Blk W × List (Mt W))} {D2 t sd en chk ln r as cd b} (law : PS.Law o X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch) (av : a.views = viewsM o P (ch.map (mb o)))
    (ru : Runs o (Fm.at' t) X ys chk) (pr : press o (Fm.at' t) d sd chk cd en ln q = some r) (hb : b ∈ rows (ch.map (·.1))) (e : q.hd.m o P = b.2.m o P)
    (kc : firmC X ms Fm d (⟨t, sd, cd, en, q⟩, .inl ys, []) (ch.map (·.1)) as ⊆ D) (w : WitClean Fm Sg ch D D2) :
    Firm o P Hs X k (cd.avk o d sd) (cd.view o sd) (rows (ch.map (·.1))) ms b r.1 r.2.1 as := by
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  have er := rows_eq H zb
  have sb := append_subset.1 kc
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ hb)
  exact firm_any (N' := (Fm.N t).split _ nc2) c law H er sb.2 (lit_any c H er av sb.2 fun m u => by simpa only [length_map] using mem_mintsT (mm m u)) (cx (F := Fm) c t) ru pr rfl rfl
    (append_subset.1 sb.1).1 (append_subset.1 sb.1).2 mz e
theorem firmC_tg (t : ∀ t, (Fm.N t).sc.core.Tg) {x bl as} : Tg (firmC X ms Fm d x bl as) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Pf.tg t _, Tg_flat fun _ => by unfold adrC; tg⟩, readC_tg (t 0).nf⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES, with no premise on any other press or signer -/
theorem bytes_firm {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {X : FeePay W4} {ms : Ms W4} (law : PS.Law oK X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch) {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {chk ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Nat × Body W4} (ru : Runs oK ((FF).at' t) X ys chk) (pr : pressL oK ((FF).at' t) d sd R chk cd en ln own q x = some r)
    (hb : b ∈ rows (ch.map (·.1))) (e : q.hd.m oK P = b.2.m oK P) (as : List (W4 × W4 × Nat)) (n : Nat) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ firmC X ms FF d (⟨t, sd, cd, en, q⟩, .inl ys, []) (ch.map (·.1)) as))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (Firm oK P H0 X n (cd.avk oK d sd) (cd.view oK sd) (rows (ch.map (·.1))) ms b r.1.1.1 r.1.1.2.1 as)) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, firmC_tg (scQuad k)⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (firm_wit law mm h.split.1.toNode.split.1.arch.2.1 ru
    (pressN_inv _ _ _ _ _ ((FF).ok t).on (pressL_inv _ _ _ _ _ (((FF).ok t).on _) pr).1).1 hb e
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_firm
#print axioms LedgerRules.ChainCircuits.FeePay.Firm.held
