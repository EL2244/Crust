import FeeChannel.HeadAdvice
import FeeChannel.MemoVersions
import FeeChannel.NoRepeat
/-! The payer's side on heads, reading k entries of an own bundle; the loss is tied to the link and to a logged press paid by gifts alone. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (k : Nat)
/-- with the order of the memo check: a fat line whose baton is the fee note is among the first k entries -/
def Lead (ys : List (PyF W)) (au vr : W) (q : SReq W) : Prop := ∀ m n, X.prs q.hd = some m → q.chg o P = some n → ∃ x ∈ q.outsAt P, ∃ r, X.line o P ys au vr q m x = some r ∧
  X.fee o P au vr q (X.mine o vr q.hd m).1 n (x, r) = true ∧ ∀ g ∈ r, g.fat = true → ∃ e ∈ (X.ents o q.hd).take k, ∃ a, e.1 = X.fatE o (X.ovk o vr) e.2 a g x.2
def First (vr : W) (b : Body W) (g : GoF W) : Prop := g.fat = true → { g with j := 0 } ∈ ((X.ents o b.toHd).take k).filterMap (X.out o P (X.ovk o vr) b)
def Log (Lg : List (SReq W)) (b : Body W) (q : SReq W) (vr : W) (g : GoF W) : Prop := q ∈ Lg ∧ (b.coin ≠ 0 → X.marked o (X.ck o vr) b.toHd = true) ∧ First o P X k vr b g
variable (au vr : W) (bs : List (Rwf W)) (ms : Ms W)
def OwnH (b : Rwf W) : Prop := ∀ x ∈ Ft.own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o), RcH o P Hs X au vr k bs ms x
/-- below t, a logged request with id = 0 and no input that the record holds has a fat entry on link l -/
def Gift (Lg : List (SReq W)) (l : Lnk W) (t : Nat) : Prop := ∃ y ∈ bs, y.1 < t ∧ ∃ q ∈ Lg, q.hd = y.2.toHd ∧ y.2.coin = 0 ∧
  (∀ t n, RcH o P Hs X au vr k bs ms (.hld t n) → n.2 ∉ q.acts true) ∧ ∃ g ∈ X.outgoing o P (X.ovk o vr) y.2, g.l = l
/-- Of a press whose bundle b has id != 0 or spends a held note: b is own; the record holds the change; the fee note, unless it is worth the cap and is the baton of b's
    thin payment on a link opened from gifts; the thin payment, but on such a link; fat payments if k entries are all. -/
def MineH (Lg : List (SReq W)) (b : Rwf W) (dp : Display (Note W) W) (ls : List (ChainCircuits.Shown W)) : Prop := let R := RcH o P Hs X au vr k bs ms
  b.2.coin ≠ 0 ∨ (∃ t y, R (.hld t y) ∧ y.2 ∈ dp.ins) → R (.own (X.hed o b)) ∧
    (∀ n, dp.chg = some n → (∃ y, R (.hld b.1 (y, atFee n b.2.fee.toNat))) ∨ n.v.toNat = dp.cap ∧ ∃ g, g.fat = false ∧ (X.cm o g, g.psi) ∈ b.2.pairs ∧
      n = bat o g.l (X.cm o g) g.x (b.2.A o) n.v ∧ Gift o P Hs X k au vr bs ms Lg g.l b.1) ∧
    ∀ x ∈ dp.outs.zip ls, x.2.fp = zero o ∧ (∃ y, R (.hld b.1 (y, x.1))) ∨ ∃ g, x.2 = X.face o (some g) ∧ x.1 = X.note o g ∧
      ((g.fat = true → (X.ents o b.2.toHd).length ≤ k) → R (.snt b.1 (b.2.A o) { g with j := 0 }) ∨ g.fat = false ∧ Gift o P Hs X k au vr bs ms Lg g.l b.1)
variable {o P Hs X k au vr bs ms} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {Sg : W × W → Prop} {lv vs} {Z : List (WB W)} {M} {J d : Nat} {z : WB W} {q : SReq W}
  {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ys : List (PyF W)} {g : GoF W} {Lg : List (SReq W)}
theorem lead_all (on : ∀ c, P.off c = false) {ls} (h : X.chk o P ys au vr q = some ls) (l : (X.ents o q.hd).length ≤ k) : Lead o P X k ys au vr q := fun m n pm e => by
  obtain ⟨_, _, p, _, f, a, _⟩ := chk_some on h
  cases p.symm.trans pm
  obtain ⟨⟨x, r⟩, mx, t⟩ := a n e
  refine ⟨x, (of_mem_zip mx).1, r, f _ mx, t, ?_⟩
  rintro g ⟨⟩ u
  obtain ⟨y, _, eg, _, en⟩ := line_some on (f _ mx)
  obtain ⟨a, ey⟩ : ∃ a, y.how = .inl a := by have : y.how.isLeft = true := (congrArg GoF.fat eg).symm.trans u
                                             cases u : y.how; exact ⟨_, rfl⟩; simp [u] at this
  simp only [ey, entry, cks_cons on, any_eq_true, beq_iff_eq] at en
  exact let ⟨e, p, q⟩ := en.2.2.1; ⟨e, (take_of_length_le l).symm ▸ p, a, q⟩
/-- Check puts the lead first -/
theorem lead_one (on : ∀ c, P.off c = false) (L : Wd o X.toPS) (hp : X.prs = X.parseF o) {r} (h : X.chkS o P ys au vr q = some r) : Lead o P X 1 ys au vr q := fun m' n' pm' en' => by
  obtain ⟨_, l, p, b, f, _⟩ := chk_some on (runs_strict on L hp ys _ _ _ _ h)
  cases p.symm.trans pm'
  simp only [chkS, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, all_eq_true] at h
  obtain ⟨n, en, c, ec, ls, el, _, ⟨⟨⟨⟨⟨⟨_, w1, w2⟩, ft⟩, em⟩, _⟩, ld⟩, fe⟩, _⟩ := h
  cases en.symm.trans en'
  have hm : X.want o P au vr q n'.v c (X.gs o au vr ls) = m' := Option.some.inj ((parse_putF L ft em).symm.trans (hp ▸ p))
  have mi : (X.mine o vr q.hd m').1 = n'.v ∧ (X.mine o vr q.hd m').2.1 = c.1.v ∧ (X.mine o vr q.hd m').2.2.1 = c.2 := by
    simp only [← hm, mine, want, hide_hide, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
  obtain ⟨eo, lk⟩ := mapM_fst (fun x y e => by split at e; cases e; rfl; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl) el
  rw [mi.1]
  cases fx : (X.gs o au vr ls).find? (·.1.x != 0) with
  | none =>
    rw [fx] at fe
    exact ⟨c, mem_of_find?_eq_some ec, none, by
      simp only [line, mi.2.1, mi.2.2]; exact ite_eq_left (Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, (find?_some ec :)⟩), fe, nofun⟩
  | some z =>
    have mz := mem_of_find?_eq_some fx
    obtain ⟨⟨x, y⟩, u, e⟩ := mem_filterMap.1 mz
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    have mx : x ∈ q.outsAt P := eo ▸ mem_map_of_mem u
    obtain ⟨i, li, ei⟩ := getElem_of_mem mx
    have t := f (x, l[i]'(b ▸ li)) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨ei ▸ getElem?_eq_getElem li, getElem?_eq_getElem _⟩))
    have t' := t
    have e := lk _ u
    simp only [line, mi.2.1, mi.2.2, on, Bool.false_or] at t'
    split at e; cases e
    obtain ⟨y', fy, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    rw [ite_eq_right ‹_›, fy] at t'
    obtain ⟨_, t1, t2⟩ := Option.map_eq_some_iff.1 t'
    cases (Option.filter_eq_some_iff.1 t1).1
    rw [fx] at fe
    refine ⟨x, mx, _, t2 ▸ t, by simpa [fee, cks, on] using fe, ?_⟩
    rintro _ ⟨⟩ ft
    obtain ⟨a, ey⟩ : ∃ a, y.how = .inl a := by cases u : y.how; exact ⟨_, rfl⟩; simp [go, u] at ft
    have x0 := find?_some fx
    obtain ⟨v, s, es⟩ := exists_cons_of_ne_nil (ne_nil_of_mem ((mem_filter (p := fun y : (GoF W × Nat × (AdF W ⊕ Ev W)) × AdF W => y.1.1.x != 0)).2
      ⟨(srt_perm o (fun y : (GoF W × Nat × (AdF W ⊕ Ev W)) × AdF W => F o (X.ck o vr) 13 [X.cm o y.1.1]) _).symm.subset
        (mem_filterMap (f := fun y : GoF W × Nat × (AdF W ⊕ Ev W) => y.2.2.getLeft?.map (y, ·)).2 ⟨_, mz, by rw [ey]; rfl⟩), x0⟩))
    obtain ⟨v1, v2⟩ := mem_filter.1 (es ▸ mem_cons_self (a := v) (l := s))
    obtain ⟨w, w1, w2⟩ := mem_filterMap.1 ((srt_perm ..).subset v1)
    obtain ⟨a', _, rfl⟩ := Option.map_eq_some_iff.1 w2
    cases one_of ld (mem_filter.2 ⟨w1, Bool.or_eq_true_iff.2 (.inr v2)⟩) (mem_filter.2 ⟨mz, Bool.or_eq_true_iff.2 (.inr x0)⟩)
    refine ⟨(X.fatE o (X.ovk o vr) (N o q.hd 1) a' (X.go o au vr y x.1.psi) x.2, N o q.hd 1), ?_, a', rfl⟩
    simp only [ents, p, Option.toList_some, flatMap_singleton, ← hm, want, order, es, cons_append, zipIdx_cons, map_cons, take_succ_cons, take_zero, mem_singleton, Fat.nix, ite_self]
variable (c : Cx o P D) (L : PS.Law o X.toPS)
include c L
theorem led {P' Hs' chk sd cd en ln dp ls ss m n} {N' : Slot o P' Hs'} (c' : Cx o P' D) (h : Fm.B Sg D z) (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss))
    (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (kc : chkC o P X ys (cd.avk o d sd) (cd.view o sd) q ⊆ D) (hd : q.hd = z.b.toHd) (ld : Lead o P' X k ys (cd.avk o d sd) (cd.view o sd) q)
    (pm : X.prs z.b.toHd = some m) (e : q.chg o P = some n) : let au := cd.avk o d sd; let vr := cd.view o sd; let w := (X.mine o vr z.b.toHd m).1
    (∃ y, IsChg o P X au vr z.b m y ∧ n = X.innN o P au vr y.psi 10 (z.b.A o) w ∧ Derived o P D n) ∨
    ∃ g, (Paid o P X D au vr q z.b g ∧ First o P X k vr z.b g) ∧ n = bat o g.l (X.cm o g) g.x (z.b.A o) w ∧ n.v.toNat = (q.display o P).cap := by
  obtain ⟨_, _, _, sg, _⟩ := press_inv pr
  have cq := cx (F := Fm) c z.t
  have dv := cq.dev c' (c'.sign sg dc).2.2; have bl := sign_cls c'.ok.on sg
  obtain ⟨v, rfl⟩ := c.par c'
  obtain ⟨⟨u, p⟩, mx, r, t, fe, fs⟩ := ld m n (hd ▸ pm) e
  have pp := (place cq h dv hd dc bl mx).1
  have pp : z.b.at p = some (u.cm o, u.psi) := by rw [Body.at, ite_eq_left (h.count.2.2.1 ▸ (List.getElem?_eq_some_iff.1 pp).1), pp]
  have kk := append_subset.1 fun _ w => kc (mem_flatMap.2 ⟨u, outsAt_fst q ▸ mem_map_of_mem mx, w⟩)
  replace t := line_some c'.ok.on t
  obtain _ | g := r <;> simp only [fee, cks_cons c'.ok.on, Bool.and_eq_true, beq_iff_eq, hd] at fe
  · rw [hd] at t; exact .inl ⟨u, ⟨(congrArg z.b.at t.1).symm.trans pp, t.2⟩, fe, derived kk.1 (congrArg Note.pk fe)⟩
  · obtain ⟨y, my, eg, en, t⟩ := t
    have ps : g.psi = u.psi := congrArg GoF.psi eg
    have pp : z.b.at p = some (X.cm o g, g.psi) := by rw [pp, ps, cm, ← show u = _ from en]
    have pd : Paid o P X D _ _ q z.b g := ⟨m, p, y, hd ▸ pm, ps ▸ eg, t, ps ▸ fun _ u => kk.2 (mem_flatMap.2 ⟨y, my, u⟩), pp⟩
    exact .inr ⟨g, ⟨pd, fun f => let ⟨e, a, _, b⟩ := fs g rfl f; mem_filterMap.2 ⟨e, hd ▸ a, (show e = (_, e.2) from Prod.ext b rfl) ▸ f ▸ out_entry L pp (congrArg Lnk.K pd.lnk.1)⟩⟩, fe.1, fe.2.1⟩
variable (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = rows ch) (kr : readC o P X au vr Hs (Fm.N 0).nfC J (rows ch) ms ⊆ D) (lt : Lit o P Hs X ms a ch au vr)
include H er kr lt
omit L in
theorem ownH_of (mz : z ∈ Z) (s : Sh Fm z q) (mk : z.b.coin ≠ 0 → X.marked o (X.ck o vr) z.b.toHd = true)
    (h : z.b.coin ≠ 0 ∨ ∃ t y, RcH o P Hs X au vr k (rows ch) ms (.hld t y) ∧ y.2 ∈ q.acts true) : OwnH o P Hs X k au vr (rows ch) ms (z.t, z.b) := fun x u => by
  have mb : (z.t, z.b) ∈ rows ch := er ▸ mem_map_of_mem mz
  obtain h | ⟨t, y, r, i⟩ := h
  · obtain ⟨y, my, e⟩ := any_eq_true.1 (mk h)
    obtain ⟨i, ei⟩ := getElem?_of_mem my
    refine .base (mem_append_left _ (mem_flatMap.2 ⟨(_, y, i), mem_ix.2 ⟨mb, mem_zipIdx_iff_getElem?.2 ei⟩, ?_⟩))
    rw [seedH, seedM_vw c.ok.on, ite_eq_left e]; exact mem_append_right _ u
  · obtain ⟨x', r', e⟩ | ⟨_, _, _, ⟨⟩⟩ := rcH_sound c.ok.on r
    cases x' <;> cases e
    obtain ⟨w, ma, e⟩ := mem_map.1 (s.1.inz.subset i)
    obtain ⟨_, _, pa⟩ := (H.body z mz).1.ap (mem_filter.1 ma).1
    have := mk_of c (fun _ u => kr (mem_append_right _ (mem_flatMap.2 ⟨y, (lt.hld t y r').1, mem_append_left _ u⟩))) (lt.hld t y r').2.1 (mem_filter.1 ma).2 pa.pos
      (e ▸ (note_cm (mem_filter.1 ma).2).symm)
    have f : files o P Hs (y.1.mkk o P y.2) (z.t, z.b) = true := this ▸ (files_of c H mz ma : files o P Hs (w.mkk o P) _ = true)
    exact .next r (mem_map_of_mem mb) ((hit_vw c.ok.on (x := .hld t y)).trans (Bool.and_eq_true_iff.2 ⟨decide_eq_true (lt.td.above _ r' _ mb f), f⟩))
      (show _ ∈ (X.ownM o P au vr _).getD [] by rw [ownM_vw]; exact u)
theorem sntH (hon : HonV o P X D (Log o P X k Lg) Fm Sg Z au) {l} (el : l = X.lnk o au vr l.pk l.dg) (lc : lnkC o X au vr l.pk l.dg ⊆ D) {vr'} (mz : z ∈ Z) (hd : q.hd = z.b.toHd)
    (s : Sh Fm z q) (h : Paid o P X D au vr' q z.b g) (e : g.l = l) (fs : First o P X k vr' z.b g) (ow : g.fat = true → OwnH o P Hs X k au vr (rows ch) ms (z.t, z.b)) :
    (∀ x ∈ X.sntI o P au vr (z.t, z.b) { g with j := 0 }, RcH o P Hs X au vr k (rows ch) ms (x.ft o)) ∨ g.fat = false ∧ Gift o P Hs X k au vr (rows ch) ms Lg l z.t := by
  induction n : z.t using Nat.strongRecOn generalizing z vr' q g with
  | _ n ih =>
    subst n
    cases f : g.fat
    · obtain ⟨y, my, lo, v, q', g', hd', s', pd, ⟨m, mk, fs'⟩, el', r⟩ := downV c L H hon mz hd s h f
      refine Classical.or_iff_not_imp_right.2 fun n x u => ?_
      have ck : X.ck o v = X.ck o vr := by
        have k1 := pd.lnk; rw [el', e] at k1
        simp only [lnkC, cons_subset] at k1 lc
        exact (c.two k1.2.1.2.2.2.1 lc.2.2.2.1 (c.two k1.2.1.2.2.2.2.1 lc.2.2.2.2.1 (congrArg Lnk.h (k1.1.symm.trans el))).2).1
      obtain t | ⟨_, w, a, b, t⟩ := ih _ lo my hd' s' pd (el'.trans e) fs' (fun f' => ownH_of c H er kr lt my s' (ck ▸ mk) (Classical.or_iff_not_imp_left.2 fun z0 => Classical.not_not.1 fun w =>
        n ⟨rfl, _, er ▸ mem_map_of_mem my, lo, q', m, hd', Classical.not_not.1 z0, fun t y r i => w ⟨t, y, r, i⟩, { g' with j := 0 }, let ⟨u, a, b⟩ := mem_filterMap.1 (fs' f'); mem_filterMap.2 ⟨u, mem_of_mem_take a,
          (K_binds c lc pd.lnk.2.1 ((congrArg Lnk.K el).symm.trans ((congrArg Lnk.K (el'.trans e)).symm.trans (congrArg Lnk.K pd.lnk.1)))).2.2 ▸ b⟩, el'.trans e⟩)) rfl
      · have v : (X.sysL o P Hs au vr).hit (.snt (y.t, y.b) { g' with j := 0 }) (z.t, z.b) = true := hits_hit (au := au) (vr := vr) (r 0).1
        refine .next (t _ (.head _)) (mem_map_of_mem (er ▸ mem_map_of_mem mz)) ((hit_vw (b := (z.t, z.b)) c.ok.on).trans (Bool.and_eq_true_iff.2 ⟨decide_eq_true lo, v⟩)) ?_
        rw [next_vw c.ok.on v]
        exact mem_map_of_mem (mem_flatMap.2 ⟨_, Option.mem_toList.2 (Option.filter_eq_some_iff.2 (r 0).symm), f ▸ u⟩)
      · exact (n ⟨rfl, w, a, Nat.lt_trans b lo, t⟩).elim
    · have := fs f
      rw [← (K_binds c lc h.lnk.2.1 ((congrArg Lnk.K el).symm.trans ((congrArg Lnk.K e).symm.trans (congrArg Lnk.K h.lnk.1)))).2.2] at this
      exact .inl fun x u => ow f _ (.tail _ (mem_map_of_mem (mem_append_right _ (mem_flatMap.2 ⟨_, this, f ▸ u⟩))))
theorem mineH_any {P' Hs' chk sd cd en ln dp ls ss} {N' : Slot o P' Hs'} (c' : Cx o P' D) (ru : Runs o P' X ys chk) (pr : press o P' d sd chk cd en ln q = some (dp, ls, ss))
    (ea : cd.avk o d sd = au) (ev : cd.view o sd = vr) (kc : devC N'.sc au q ++ chkC o P X ys au vr q ⊆ D) (ld : Lead o P' X k ys au vr q)
    (hon : HonV o P X D (Log o P X k Lg) Fm Sg Z au) (mz : z ∈ Z) (e : q.hd.m o P = z.b.m o P) : MineH o P Hs X k au vr (rows ch) ms Lg (z.t, z.b) dp ls := by
  subst ea ev
  have kc := append_subset.1 kc
  obtain ⟨rfl, hd, s, l, m, v⟩ := pressed c c' (H.body z mz).1 ru pr kc.1 kc.2 e
  unfold MineH; intro R h
  have ow := ownH_of c H er kr lt mz s v.mark h
  have kp {y} (u : y ∈ X.kept o P _ _ z.b []) : R (.hld z.t y) := ow _ (.tail _ (mem_map.2 ⟨.hld z.t y, mem_append_left _ (mem_map_of_mem u), rfl⟩))
  have st {g} (p : Paid o P X D _ (cd.view o sd) q z.b g) f := sntH c L H er kr lt hon p.lnk.1 p.lnk.2.1 mz hd s p rfl f fun _ => ow
  refine ⟨ow _ (.head _), fun n u => ?_, fun x mx => (v.out x mx).imp (·.imp_right fun t => let ⟨_, u⟩ := v.chg c.ok.on t; ⟨_, kp u⟩) fun ⟨g, f, n, p⟩ =>
    ⟨g, f, n, fun t => (st p fun f => ?_).imp_left (· _ (.head _))⟩⟩
  · have t := (congrArg Prod.fst (cons.inj (s.1.chg n u).2.2.1).1).symm
    obtain ⟨_, b, u, _⟩ | ⟨g, ⟨p, f⟩, u, w⟩ := led c L c' (H.body z mz).1 pr kc.1 kc.2 hd ld v.prs u
    · exact .inl ⟨_, kp ((mem_kept c.ok.on).2 ⟨m, v.prs, congrArg Note.pk u, .inl ⟨_, b.1, .inr ⟨Prod.ext rfl (congrArg (atFee · _) u), t⟩⟩⟩)⟩
    · refine (st p f).imp (fun r => ⟨_, r (.hld z.t (X.batK o (cd.avk o d sd) (cd.view o sd) g, atFee n z.b.fee.toNat)) (.tail _ (mem_map_of_mem ((mem_kept c.ok.on).2 ⟨m, v.prs, (congrArg Note.pk u).trans (by
        rw [PK.pk, Safe.u_on c.ok.on]; exact congrArg (o.H DomainTagNumber.pk [·, _]) (congrArg Lnk.h p.lnk.1)), .inr ⟨_, .head _, Prod.ext rfl (congrArg (atFee · _) u), t⟩⟩)))⟩)
        fun r => ⟨w, g, r.1, let ⟨_, _, _, _, _, _, _, p⟩ := p; mem_of_getElem? p, by rw [u]; rfl, r.2⟩
  · obtain ⟨_, _, _, _, _, _, _, me, pr⟩ := p.fat c hd f
    exact mem_filterMap.2 ⟨_, (take_of_length_le (t f)).symm ▸ me, f ▸ out_entry L pr (congrArg Lnk.K p.lnk.1)⟩
omit H er kr lt
variable (X Fm d k) in
/-- a logged press under this memo version puts its lead among the first k entries; other versions have another par -/
def Pf.Led (x : FeePay W × Pf W) : Prop := x.2.Ok x.1 Fm d ∧ (x.1.par o ≠ X.par o ∨ x.1 = X ∧ ∀ ys, x.2.2.1 = .inl ys →
  Lead o (Fm.at' x.2.1.t) X k ys (x.2.1.c.avk o d x.2.1.sd) (x.2.1.c.view o x.2.1.sd) x.2.1.q)
variable (o d) in
/-- the logged requests under the account au -/
def logAt (Lg : List (FeePay W × Pf W)) (au : W) : List (SReq W) := (Lg.filter fun x => x.2.1.c.avk o d x.2.1.sd = au).map (·.2.1.q)
theorem hon_ofH {Ver ad p} {Lg : List (FeePay W × Pf W)} (lg : ∀ x ∈ Lg, Pf.Led X k Fm d x ∧ x.2.calls x.1 Fm d ⊆ D) (pc : polQ o ad 1 p ⊆ D) (hz : ∀ z ∈ Z, Fm.B Sg D z)
    (n : ¬ Forged o P Ver (Lg.map (·.2)) p (Z.map (·.b))) : HonV o P X D (Log o P X k (logAt o d Lg (p.au o ad))) Fm (SgQ o ad 1 Ver D) Z (p.au o ad) := fun y my lo hi s => by
  refine Classical.byContradiction fun u => n ⟨_, mem_map_of_mem my, lo, hi, (s p pc rfl).imp fun k v => ⟨v, forall_mem_map.2 fun x mx m => u ?_⟩⟩
  obtain ⟨⟨ok, t⟩, kc⟩ := lg x mx
  obtain ⟨ks, a, b, e, f⟩ := Pf.run c ok kc m
  refine ⟨_, _, ks, a, b, e, fun r hd => r ▸ (f y (hz y my) hd).imp_left fun f => t.elim (f.ver c.ok.on <| .inr ·) fun ⟨ex, t⟩ n en => ⟨(f n en).1, .inr ?_⟩⟩
  obtain ⟨_, p, ys | j, ss⟩ := x <;> cases ex <;> obtain ⟨_, _, _, _, pr, ru⟩ := ok <;> have kc := append_subset.1 kc
  · obtain ⟨_, _, _, _, m, v⟩ := pressed c (cx c p.t) (hz y my) ru pr kc.1 kc.2 (by rw [hd])
    exact (led c L (cx c p.t) (hz y my) pr kc.1 kc.2 hd (t ys rfl) v.prs en).imp (fun ⟨_, _, _, d⟩ => d)
      fun ⟨g, ⟨pd, fs⟩, u, _⟩ => ⟨_, g, _, ⟨pd, mem_map_of_mem (mem_filter.2 ⟨mx, decide_eq_true rfl⟩), v.mark, fs⟩, hd ▸ u⟩
  · exact .inl (derived kc.2 (ru n en))
omit c L
variable (X Fm d k ms a) in
/-- the premises of exactH; the record against the block reader; the payer's side of each logged press under (au, vr) -/
def Heads (Ver : W × W → Prop) (ad : Nat) (Lg : List (FeePay W × Pf W)) (p : Quo W) (bl : List (Blk W)) (au vr : W) : Prop :=
  Lit o P Hs X ms a bl au vr ∧ ((rows bl).map (·.2.A o)).Nodup ∧ ∀ y ys ss, (X, y, .inl ys, ss) ∈ Lg → y.c.avk o d y.sd = au → y.c.view o y.sd = vr → p.au o ad = au →
    ∀ chk ln dp ls, Runs o (Fm.at' y.t) X ys chk → press o (Fm.at' y.t) d y.sd chk y.c y.en ln y.q = some (dp, ls, ss) → ∀ b ∈ rows bl, y.q.hd.m o P = b.2.m o P →
      MineH o P Hs X k au vr (rows bl) ms (logAt o d Lg au) b dp ls ∨ Forged o P Ver (Lg.map (·.2)) p (Safe.bodies bl)
variable (X Fm d ms) in
def headC (ad : Nat) (Lg : List (FeePay W × Pf W)) (p : Quo W) (bl : List (Blk W)) (au vr : W) : List (Safe.Call W) :=
  Lg.flatMap (fun x => x.2.calls x.1 Fm d) ++ polQ o ad 1 p ++ readC o P X au vr Hs (Fm.N 0).nfC (bl.length / P.E + 1) (rows bl) ms
theorem heads_wit {ch : List (Blk W × List (Mt W))} {Ver ad D2 p} {Lg : List (FeePay W × Pf W)} (law : PS.Law o X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch)
    (lg : ∀ x ∈ Lg, Pf.Led X k Fm d x) (av : a.views = viewsM o P (ch.map (mb o))) (kc : headC X ms Fm d ad Lg p (ch.map (·.1)) au vr ⊆ D) (w : WitClean Fm (SgQ o ad 1 Ver D) ch D D2) :
    Heads X k ms Fm d a Ver ad Lg p (ch.map (·.1)) au vr := by
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  have er := rows_eq H zb
  have sb := append_subset.1 kc
  have sc := append_subset.1 sb.1
  have lt := lit_any c H er av sb.2 fun m u => by simpa only [length_map] using mem_mintsT (mm m u)
  refine ⟨lt, lt.nd.map_on fun _ m _ m' => A_once c H er m m', ?_⟩
  rintro y ys ss my rfl rfl pa chk ln dp ls ru pr b hb e
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ hb)
  exact Classical.or_iff_not_imp_right.2 fun n => mineH_any (N' := (Fm.N y.t).split _ nc2) c law H er sb.2 lt (cx (F := Fm) c y.t) ru pr rfl rfl (fun _ u => sc.1 (mem_flatMap.2 ⟨_, my, u⟩))
    (((lg _ my).2.resolve_left (· rfl)).2 ys rfl)
    (pa ▸ hon_ofH (Fm := Fm.split _ nc2) c law (fun x m => ⟨lg x m, fun _ u => sc.1 (mem_flatMap.2 ⟨x, m, u⟩)⟩) sc.2 (fun z m => (H.body z m).1) (zb ▸ n)) mz e
theorem headC_tg (t : ∀ t, (Fm.N t).sc.core.Tg) {ad Lg p bl} : Tg (headC X ms Fm d ad Lg p bl au vr) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => Pf.tg t _, by unfold polQ; tg⟩, readC_tg (t 0).nf⟩
/-- THE JOIN on heads. Found (finalS) and an exact session (exactH) of a copy of the payee: each payment shown under the fingerprint of its address is held, unless decapsulation fails on the payee's key for a mined pair. -/
theorem topH {cap lazy up h b dp ls as ms0 y w w'} (f : Found o P Hs X a ch ms0 au vr b dp ls as) (my : y ∈ as) (q0 : 0 < X.q (X.ik o y.2.1)) (jl : y.2.2 < 2 ^ 128)
    (e : Exact o P Hs X y.1 y.2.1 k cap (rows ch) ms lazy up h w w') : ∀ x ∈ dp.outs.zip ls, x.2.fp ≠ zero o → x.2.fp = X.fp o (full o P X y).pk (FeePay.dg o (full o P X y)) →
      (∃ g, .rcv b.1 (b.2.A o) g ∈ w'.S ∧ X.note o g = x.1 ∧ o.H DomainTagNumber.stx g.bx.2 = x.2.text ∧ .hld b.1 (X.pub o y.1 y.2.1 y.2.2, x.1) ∈ w'.S) ∨
      ∃ u ∈ (Safe.bodies ch).flatMap (·.pairs), X.Fails (X.dk o (X.ik o y.2.1) y.2.2) (o.H DomainTagNumber.sm [X.ovk o vr, x.2.fp, u.1]) := fun x m n ef => by
  obtain ⟨t, _⟩ | ⟨g, t1, _, t2, _, t⟩ := f.2.2 x m; exact (n t).elim
  refine (t y my q0 jl ef).imp_left fun ⟨⟨l, s, el, v⟩, _⟩ => ?_
  have := e.got _ (by rw [el, append_cons]; exact walk_mono v)
  exact ⟨_, this (.head _), t2.symm, by rw [t1]; rfl, t2 ▸ this (.tail _ (.head _))⟩
/-- SOUND on heads: receipts are Cr's; a held note is found by the block reader, and is hit iff its nullifier shows -/
theorem Lit.heads (on : ∀ c, P.off c = false) (lt : Lit o P Hs X ms a ch au vr) :
    (∀ t A g, RcH o P Hs X au vr k (rows ch) ms (.rcv t A g) → ∃ b, (b, g) ∈ X.got o P Hs au vr (rows ch) ∧ b.1 = t ∧ b.2.A o = A) ∧
    ∀ t y, RcH o P Hs X au vr k (rows ch) ms (.hld t y) → y ∈ X.found o P Hs au vr (rows ch) (ms.map (·.2)) ∧
      ((∃ b ∈ rows ch, (X.sysH o P Hs au vr).hit (.hld t y) (vw o P X k b) = true) ↔ a.live o P Hs (y.1.mkk o P y.2) = false) := by
  refine ⟨fun t A g r => ?_, fun t y r => ?_⟩ <;> obtain ⟨x, r, e⟩ | ⟨_, _, _, ⟨⟩⟩ := rcH_sound on r <;> cases x <;> cases e
  · exact ⟨_, (lt.rcv _ _).1 r, rfl, rfl⟩
  · refine ⟨(lt.hld t y r).1, (exists_congr fun b => and_congr_right fun m => ?_).trans (lt.hld t y r).2.2⟩
    erw [hit_vw on (x := .hld t y), Bool.and_eq_true]
    exact ⟨(·.2), fun u => ⟨decide_eq_true (lt.td.above _ r b m (Sys.hit_files u)), u⟩⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES, for any keys (au, vr), reading n entries of an own bundle -/
theorem bytes_heads {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {X : FeePay W4} {ms : Ms W4} (law : PS.Law oK X.toPS) (mm : ∀ m ∈ ms, (m.1, m.2.2) ∈ mintsT ch) {d n : Nat} (au vr : W4)
    {Lg : List (FeePay W4 × Pf W4)} (lg : ∀ x ∈ Lg, Pf.Led X n FF d x) (p : Quo W4) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ headC X ms FF d ad Lg p (ch.map (·.1)) au vr))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (Heads X n ms FF d (archS oK P H0 (FF).sch (ch.map (mb oK))) Ver ad Lg p (ch.map (·.1)) au vr)) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, headC_tg (scQuad k)⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (heads_wit law mm lg h.split.1.toNode.split.1.arch.2.1
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_heads
#print axioms LedgerRules.ChainCircuits.FeePay.topH
#print axioms LedgerRules.ChainCircuits.FeePay.Lit.heads
#print axioms LedgerRules.ChainCircuits.FeePay.lead_one
