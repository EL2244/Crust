import WalletProgram.KeysGame
import WalletProgram.CloseFeedRings
/-! An invariant I of worlds that reads forms and QUIET's alarm, beside a plug. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight Book Eqv Prim Pre Play emit close)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} (Λ : Laws L S U G) {p : Plug S U G} {w v z : World L.prog} {e e' : HE L.prog} {V : List E.I} {g : Cfg N}
attribute [local irreducible] HushGames.close HushGames.feed HushGames.emit HushGames.answer HushGames.mine
/-- B: the servers' clause fails -/
structure Beside (p : Plug S U G) (B : Prop) (I : World L.prog → Prop) : Prop where
  nil : I {}
  mild : ∀ {w v}, Le w v → v.forms = w.forms → v.recs.length = w.recs.length → (.quiet ∈ v.alarm → .quiet ∈ w.alarm ∨ B) → I w → I v
  soft : ∀ {w v}, HushGames.Soft U G w v → v.forms = w.forms → I w → I v
  emit : ∀ {z w i co h V x y l}, Hot S U G z w i h V → HushGames.SnapQ z h → Le (emit G i co w y) z → Fact U G w h.e x h.st.2 y → (∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) → p.Gl w → p.K w h.e V (y :: l) → I w → I (emit G i co w y)
/-- the same, counting rings -/
structure BesideN (p : Plug S U G) (B : Prop) (I : World L.prog → Prop) : Prop where
  nil : I {}
  mild : ∀ {w v}, Le w v → v.forms = w.forms → v.recs.length = w.recs.length → v.alarm.count .quiet = w.alarm.count .quiet ∨ B → I w → I v
  soft : ∀ {w v}, HushGames.Soft U G w v → v.fq = w.fq → I w → I v
  emit : ∀ {z w i co h V x y l}, Hot S U G z w i h V → HushGames.SnapQ z h → Le (emit G i co w y) z → Fact U G w h.e x h.st.2 y → (∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) → p.Gl w → p.K w h.e V (y :: l) → I w → I (emit G i co w y)
theorem Beside.n {B I} (X : Beside p B I) : BesideN p B I := ⟨X.nil, fun a b c d => X.mild a b c fun m => d.imp_left fun e => count_pos_iff.1 (e ▸ count_pos_iff.2 m), fun a b => X.soft a (congrArg (·.1) b), X.emit⟩
variable {B I} (X : BesideN p B I)
include Λ X
theorem emits_q {i co x} : ∀ (os : List _) {w : World L.prog} {h}, Rest p w (some i) → Hot S U G z w i h V → Le (os.foldl (emit G i co) w) z → (∀ y ∈ os, Fact U G w h.e x h.st.2 y) →
    (∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) → p.K w h.e V os → I w → HushGames.SnapQ z h → I (os.foldl (emit G i co) w)
  | [], _, h, r, a, _, _, _, k, y, _ => y
  | o :: os, w, h, r, a, l, f, ac, k, iw, sn => by
    have fm := HushGames.emit_fm (E := G) i co w o; have l1 := (HushGames.emits_fm i co os _).le.trans l; obtain ⟨ef, vt⟩ := HushGames.emit_ef (E := G) (co := co) a.at' o; obtain ⟨⟨t, t1, t2, -, t3⟩, ot⟩ := ef.get a.at'
    have wi := ((HushGames.fr_emit o).st (a.fin.ins.le l1).rq').2.1 a.wi; have fo := f o mem_cons_self; obtain ⟨gl, k'⟩ := p.emit a l1 fo ac r.gl k; have ci := a.ci.of fm.same.2.1 fm.same.2.2.1
    have iv := X.emit a sn l1 fo ac r.gl k iw; have sn := sn.emit a.at' t1
    rw [foldl_cons] at l ⊢; generalize emit G i co w o = v at *; have j := a.j.le Λ fm.le a.wi wi
    have sh : t.shown = h.shown ∨ ∃ k, Lit w h.st.2.s k ∧ ∀ s ∈ t.shown, s.1 = L.up k.2.1.tip := by cases fo <;> first | exact .inl t3 | (rename_i d; cases o <;> first | exact .inl t3 | cases d) | exact .inr ⟨_, ‹_›, by rw [t3]; rintro _ ⟨⟩; rfl⟩
    have gt (k u n) := (a.got k u n).imp_left fun q y m => At.le fm.le (q y m)
    obtain ⟨own, grp, born, upto, st, ln, armed, last, got, ok, began, heard, gots, _, shown, _⟩ := t; simp only [HE.fix, HushGames.Host.e, HE.mk.injEq, true_and] at t2
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := t2
    refine (emits_q os (r.to Λ fm.le a.wi wi ci ef.same.2 (fun y u => (vt y u).imp_right fun qs x m => ?_) gl (fun y u => .inl ?_) fun y u => ⟨y, rfl, u.imp (ef.same.1 ▸ ·) fun ⟨j, n, u⟩ => ⟨j, n, ot j (fun q => n (q ▸ rfl)) ▸ u⟩⟩)
      ⟨a.fin, wi, ci, t1, ⟨⟨j.own.cfg, j.own.own, j.own.heard, j.own.last⟩, j.u, j.m.to ⟨rfl, rfl⟩ (fun _ => id) (Nat.le_refl _) (fun o u => ⟨o, u, Nat.le_refl _⟩) fun s u => ?_⟩, l1, a.snap, gt⟩ l
      (fun y u => (f y (mem_cons_of_mem _ u)).le Λ fm.le fm.same.1 a.wi wi (by exact rfl) (by exact sh.imp_right fun ⟨k, q, _⟩ => ⟨k, q⟩)) (fm.same.2.2.2 ▸ ac) (k' _ t1) iv sn :)
    · obtain ⟨q, s⟩ := qs; subst q; cases fo; contradiction; rename_i d; obtain ⟨_, d, q⟩ := d; obtain ⟨j, d1, d2⟩ := Option.bind_eq_some_iff.1 d; rw [s, show h.grp = _ from d1] at m; cases d2.symm.trans m; exact q
    · rcases mem_append.1 u with u | u; rotate_left; exact ⟨y, mem_append_right _ (ef.same.1 ▸ u), rfl⟩
      obtain ⟨n, u⟩ := mem_iff_getElem?.1 u; by_cases q : n = i
      · subst q; cases t1.symm.trans u; exact ⟨h, mem_append_left _ (mem_of_getElem? a.at'), rfl⟩
      · exact ⟨y, mem_append_left _ (mem_of_getElem? (ot n q ▸ u)), rfl⟩
    · rcases sh with sh | ⟨k, q, sh⟩; exact j.m.shown s (sh ▸ u : s ∈ h.shown)
      obtain ⟨c, c1, c2, -⟩ := (j.m.key k q.1).2.1; exact ⟨k, q.1, q.2.2.2.1, (gt k q.1 q.2.2.2.1).1, c, c1, c2.trans (sh s u).symm, Nat.le_trans (Nat.le_of_eq (j.m.view Λ wi q.1 c1 c2).2.1.symm) (mx_ge q.1)⟩
theorem close_q {i co old tok x} {h : HushGames.Host L.prog} (r : Rest p w (some i)) (wi : WInv U G w) (lt : i < w.hosts.length) (l : Le (close G w i co h old tok h.st.2.out) z) (fin : HushGames.Fin U G z)
    (o : Own G w h.e h.st.1) (m : M S U G w h.e h.st.2 V) (ok : ∀ o ∈ h.ok, o ≤ w.now) (f : ∀ y ∈ h.st.2.out, Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a)
    (k : ∀ a c, p.K w { h.e with got := a, gots := c } V h.st.2.out) (iw : I w) (nb : HushGames.Loud h old tok h.st.2.out ∨ ¬HushGames.Twins (close G w i co h old tok h.st.2.out) → B) : I (close G w i co h old tok h.st.2.out) := by
  obtain ⟨s, s1, s2, -⟩ := HushGames.close_snap (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := h.st.2.out) lt; have s1 := l.snaps s1
  obtain ⟨t, al, ⟨e, a1, -, a2, a3⟩, a4, a5⟩ := HushGames.close_eq2 lt (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := h.st.2.out); have a5 := a5.imp fun _ y => And.intro (l.snaps y.1) y.2; have a4 := a4.imp_right nb; clear nb; rw [e] at l ⊢
  have tp : At w (L.prog.tip h.st) fun _ => True := by
    cases c : h.st.2.s.core; exact ⟨[], r.ci.sfx _ r.ci.best [] nil_suffix, by show _ = L.up _; rw [c]; exact Λ.C.gen.symm, trivial⟩; exact tip_kv (kv_mem c) ▸ (m.key _ (kv_mem c)).2.1
  have q1 : Eqv w { w with hosts := w.hosts.set i t, alarm := al } := ⟨by simp, fun _ => id, a1 (by obtain ⟨c, c1, c2, -⟩ := tp; rw [← c2, HushGames.chain_eq Λ.uq wi.ch c1]; rfl)⟩
  have w1 : WInv U G { w with hosts := w.hosts.set i t, alarm := al } := ⟨wi.rc, wi.un, wi.ac, wi.ch, wi.wf⟩
  have gt : ∀ k ∈ h.st.2.s.sig.kv, k.2.2.1 ≠ 0 → Gots w t.gots h.st.2.s.sig k.2.2.2 ∧ ∃ y ∈ t.got, (L.up k.2.1.tip, y) ∈ t.gots := fun k u n => by
    obtain ⟨b1, c, c1, c2, b, b2, b3⟩ := (m.key k u).2.2 n; rw [show t.gots = _ from (congrArg HE.gots a2 :), tip_kv u]; rw [tip_kv u, ← c2, HushGames.chain_eq Λ.uq wi.ch c1, if_pos (by simp only [Option.bind_some, Option.mem_def.1 b2, Option.any_some, contains_iff_mem]; exact b3), c2] at a3
    have old : Gots w (if h.shown.isSome then h.gots else []) h.st.2.s.sig k.2.2.2 := by cases y : h.shown; exact nofun; obtain ⟨_, y1, -, y2, -⟩ := m.shown _ y; cases u.symm.trans y1; exact y2
    cases y : Option.filter _ (h.gots.lookup (L.up k.2.1.tip)) <;> rw [y] at a3 <;> rw [a3] <;> refine ⟨fun x v => (mem_cons.1 v).elim (fun v => v ▸ ?_) (old x), _, rfl, mem_cons_self⟩
    · exact ⟨c, c1, c2, (m.view Λ wi u c1 c2).2.1 ▸ mx_ge u, fun _ => b1⟩
    · have y := Option.filter_eq_some_iff.1 y; rw [if_pos y.2] at old; exact old _ (look y.1)
  have k := (p.eqv q1).2 (a2 ▸ k _ _ : p.K w t.e V _); clear a1 a3 e
  obtain ⟨own, grp, born, upto, st, ln, armed, last, got, ok', began, heard, gots, _, shown, _⟩ := t; simp only [HushGames.Host.e, HE.mk.injEq] at a2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -, rfl, -, rfl, rfl, -, rfl, -⟩ := a2
  have q2 (u : World L.prog) : Eqv u { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (L.prog.disk h.st).1 } := ⟨by simp, subset_append_left .., fun _ => .inl⟩
  have l1 := (q2 _).le.trans l
  refine X.mild (q2 _).le rfl rfl (.inl rfl) (emits_q Λ X (co := co) (x := x) h.st.2.out (r.to Λ q1.le wi w1 (r.ci.of rfl rfl) rfl (fun _ => .inl) ((p.eqv q1).1 r.gl)
      (fun y u => (mem_append.1 u).elim (fun u => (mem_or_eq_of_mem_set u).imp (⟨y, mem_append_left _ ·, rfl⟩) fun q => by rw [q]; exact ok) fun u => .inl ⟨y, mem_append_right _ u, rfl⟩)
      fun y u => ⟨y, rfl, u.imp_right fun ⟨j, n, u⟩ => ⟨j, n, by rwa [getElem?_set_ne (i := i) (j := j) fun q => n (q ▸ rfl)] at u⟩⟩)
    ⟨fin, w1, r.ci.of rfl rfl, getElem?_set_self lt, J.le Λ q1.le wi w1 ⟨⟨o.cfg, o.own, o.heard, o.last⟩, s2.1 ▸ (fin.ins.st s s1).1, m.to ⟨rfl, rfl⟩ (fun _ => id) (Nat.le_refl _) (fun o u => ⟨o, u, Nat.le_refl _⟩)
      fun y u => let ⟨k, a, b, _, c⟩ := m.shown y u; ⟨k, a, b, (gt k a b).1, c⟩⟩, (HushGames.emits_fm ..).le.trans l1, ⟨s, s1, s2.2⟩, gt⟩ l1 (fun y u => (f y u).le Λ q1.le rfl wi w1 (by exact rfl) (by exact .inl rfl)) ac k (X.mild q1.le rfl rfl a4 iw) a5)
theorem feed_q {i co x h} (r : Rest p w none) (wi : WInv U G w) (a : w.hosts[i]? = some h) (pre : Pre G w h x) (uc : U.word co) (l : Le (HushGames.feed G i co w x) z) (fin : HushGames.Fin U G z) (iw : I w) (nb : h.began = true ∧ HushGames.loud h.st x (L.prog.step h.st w.now co x) = true ∨ ¬HushGames.Twins (HushGames.feed G i co w x) → B) : I (HushGames.feed G i co w x) := by
  have lw := (HushGames.feed_fm i co w x).le.trans l; obtain ⟨b, bk, e, bg⟩ := HushGames.feed_eq2 (E := G) (co := co) (x := x) a; rw [e] at l nb ⊢; obtain ⟨V, j, rj⟩ := r.hosts h (.inr ⟨i, nofun, a⟩)
  have lt := (List.getElem?_eq_some_iff.1 a).1; obtain ⟨s, s1, s2, s3⟩ := HushGames.close_snap (E := G) (co := co) lt; have s1 := l.snaps s1; have us := fin.ins.st s s1
  have ok : (∀ o ∈ h.ok, ∃ o' ∈ b.ok, o ≤ o') ∧ ∀ o ∈ b.ok, o ≤ w.now := by
    have := r.ok h (mem_append_left _ (mem_of_getElem? a)); rw [bk.ok]; split; exact ⟨fun o u => ⟨_, rfl, this o u⟩, by simp⟩; exact ⟨fun o u => ⟨o, u, Nat.le_refl _⟩, this⟩
  have b1 : b.own = h.own ∧ b.grp = h.grp ∧ b.born = h.born := ⟨(congrArg HE.own bk.e :), (congrArg HE.grp bk.e :), (congrArg HE.born bk.e :)⟩; have b2 : b.e.last = w.now := (congrArg HE.last bk.e :)
  have own : Own G w b.e h.st.1 := by
    rw [bk.e]; refine ⟨j.own.cfg, j.own.own, fun y u => (mem_append.1 (bk.heard ▸ u)).elim (fun u => ?_) (j.own.heard y), Nat.le_refl _⟩
    split at u; rotate_left; cases u; simp only [Pre, HushGames.heardOk, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq] at pre
    obtain ⟨c, c1, t, c2, c3⟩ := pre.1 y u; cases c <;> cases c2; exact ⟨_, _, c1, c3⟩
  have m := j.m.to (e' := b.e) ⟨b1.1, b1.2.1⟩ (show _ ⊆ b.heard from bk.heard ▸ subset_append_right ..) (b2 ▸ j.own.last) ok.1 (by rw [bk.e]; exact j.m.shown)
  have cx : Cx U G w b.e { h.st.2 with out := [] } x (L.dn co) := ⟨wi, r.ci, (fin.ins.le lw).act, own, b2, rfl, ⟨h.st.2, j.u, rfl, rfl⟩, by have := us.1; rw [s2.1] at this; exact this,
    fun q => by subst q; exact ⟨us.2 _ _ _ _ _ _ (s3 _ rfl), show _ ⊆ b.heard from bk.heard ▸ subset_append_left ..⟩, fun q => by subst q; exact pre.1, fun q => by
      subst q; rw [bk.e]; rcases pre with ⟨t, t1, rfl, t2, t3⟩ | ⟨-, t1, t2⟩; rotate_left; exact ⟨fun _ u => (nomatch t1.symm.trans u), t2⟩
      obtain ⟨_, y, y1, y2, -⟩ := wi.rc _ (mem_map_of_mem t1) _ t2; exact ⟨fun _ u => ⟨y, t.id, mem_map.2 ⟨t, t1, by rw [HushGames.Rec.ess, t2, t3.trans u, show t.scr = _ from y2]; rfl⟩⟩, HushGames.sigOk_ans t1 t2⟩,
    fun q => by subst q; exact bk.ok, (Λ.C.ud co).symm ▸ uc⟩
  obtain ⟨V', m', f, k⟩ := p.step lw fin ⟨s, s1, s2.2.1.trans b1.1, s2.2.2.1.trans b1.2.1, s2.2.2.2.trans b1.2.2⟩ r.gl j rj pre bk cx ⟨m.inv, m.nil, m.fs, m.key, m.hs, m.seen, m.ok, m.top, m.found, m.shown, m.cd, m.via⟩
  exact close_q Λ X (h := { b with st := _ }) r.but wi lt l fin ⟨own.cfg, own.own, own.heard, own.last⟩ (m'.to ⟨rfl, rfl⟩ (fun _ => id) (Nat.le_refl _) (fun o u => ⟨o, u, Nat.le_refl _⟩) m'.shown) ok.2
    (fun y u => (f y u).le Λ (.refl w) rfl wi wi (by exact rfl) (by exact .inl rfl)) (fun _ _ _ _ q => cx.act (Option.some.inj q)) k iw fun y => nb (y.imp_left fun y => ⟨bg ▸ y.1, y.2⟩)
theorem boot_q {i own grp born upto src adv ro on co} (r : Rest p w none) (wi : WInv U G w) (a : HushGames.move G w (.boot i own grp born upto src adv ro on co) = some v) (l : Le v z) (fin : HushGames.Fin U G z) (iw : I w) (nb : ¬HushGames.Twins v → B) : I v := by
  simp only [HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, HushGames.grd, Bool.and_eq_true, decide_eq_true_eq] at a; obtain ⟨_, gd, rfl⟩ := a
  generalize hh : HushGames.Host.mk .. = h at l nb ⊢; obtain ⟨p1, p2, -⟩ := HushGames.put_at (E := G) (h := h) gd.1.1; have lt := (List.getElem?_eq_some_iff.1 p1).1
  have q : Eqv w (HushGames.put w i h) := ⟨⟨rfl, rfl, rfl, rfl, HushGames.put_e, rfl, rfl⟩, fun _ => id, fun _ => .inl⟩
  have w1 := (HushGames.fr_put.st (fin.ins.le ((HushGames.close_fm (h := h) p1 rfl).le.trans l)).rq').2.1 wi
  have r1 : Rest p (HushGames.put w i h) (some i) := r.to Λ q.le wi w1 (r.ci.of rfl rfl) rfl (fun _ => .inl) ((p.eqv q).1 r.gl)
    (fun y u => (mem_append.1 u).elim (fun u => (p2 y u).symm.imp (⟨y, mem_append_left _ ·, rfl⟩) fun t => by subst t hh; exact nofun) fun u => .inl ⟨y, mem_append_right _ u, rfl⟩)
    fun y u => ⟨y, rfl, u.imp_right fun ⟨j, n, u⟩ => ⟨j, nofun, by
      have n : i ≠ j := fun t => n (t ▸ rfl); simp only [HushGames.put] at u; split at u; rwa [getElem?_set_ne n] at u
      rwa [getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 u).1; simp at this; omega)] at u⟩⟩
  obtain ⟨s, s1, s2, -⟩ := HushGames.close_snap (E := G) (co := co) lt; have us := (fin.ins.st s (l.snaps s1)).1; rw [s2.1] at us; clear s1 s2 p2 p1
  generalize hs : src.getLeft?.bind (w.snaps[·]?) = sn at *; generalize hf : Option.getD (α := List L.prog.File) _ _ = fs at *; generalize hr : HOrElse.hOrElse (α := Option (N.Ro × Bool)) _ _ = ro' at *
  have sj (s) (u : s ∈ sn) := r1.hosts s (.inl (by subst hs; obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 u; exact mem_of_getElem? u))
  have ff : ∀ f ∈ fs, FOk S U G (HushGames.put w i h) f ∧ p.F (HushGames.put w i h) f := fun f u => by
    subst hf; cases sn; (obtain ⟨_, -, u⟩ := mem_filterMap.1 u; exact r1.files f (mem_of_getElem? u)); obtain ⟨V, a, b⟩ := sj _ rfl; exact ⟨disk_ok Λ a f u, p.disk a b f u⟩
  have o : Own G (HushGames.put w i h) h.e (h.e.cfg G) := by
    subst hh; refine ⟨rfl, ⟨gd.1.2, fun t => ?_⟩, nofun, Nat.le_refl _⟩; have := gd.2; cases grp; cases t; simpa [HE.g, HushGames.Host.e, Option.any_eq_true] using this
  obtain ⟨t, e, m, f, t1, t2, t3, t4⟩ := boot_m Λ (fs := fs) (r := ro') (a := (adv.getD ((sn.map (L.prog.disk ·.st)).map (·.2))).getD L.prog.adv0) w1 r1.ci o (by subst hh; rfl) (fun y u => (ff y u).1) fun x u => by
    have gh : h.e.g G = grp.bind (G.grps[·]?) := by subst hh; rfl
    subst hr; rw [gh]; simp only [Option.mem_def, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.any_eq_true, beq_iff_eq] at u
    rcases u with ⟨y, ⟨j, rfl, u⟩, rfl⟩ | ⟨-, y, ⟨-, k, ⟨x, u1, u2⟩, u3⟩, rfl⟩
    · obtain ⟨x, a, -⟩ := o.own.2 (by subst hh; rfl); rw [gh] at a; exact ⟨x, a, _, r1.vlt ((own, j), y) (by obtain ⟨_, _, u, -⟩ := lookup_eq_some_iff.1 u; simp [HushGames.put, u]) x a, rfl⟩
    · have u1 := Option.bind_eq_some_iff.2 u1; exact ⟨x, u1, k, HushGames.key_mono Λ.A wi w1 q.le.ap (h.e.mem (gh ▸ u1)) u2, u3⟩
  have st : h.st = ⟨_, t⟩ := by subst hh; exact congrArg (·.1) e
  have ln : h.armed = [] ∧ h.shown = none ∧ h.ok = none ∧ (h.e.know = [] ∧ h.e.stop = [] ∧ h.e.sig = [] ∧ (h.e.mix = false → fs = []) ∨ ∃ s ∈ sn, (h.e.own, h.e.grp, h.e.born, h.e.know, h.e.stop, h.e.sig, h.e.nay, h.e.mix) = (s.e.own, s.e.grp, s.e.born, s.e.know, s.e.stop, s.e.sig, s.e.nay, s.e.mix)) := by
    subst hh; refine ⟨rfl, rfl, rfl, ?_⟩; dsimp only [HushGames.Host.e]; cases y : Option.filter _ sn; exact .inl ⟨rfl, rfl, rfl, by simp⟩
    obtain ⟨y, y'⟩ := Option.filter_eq_some_iff.1 y; simp only [Bool.and_eq_true, beq_iff_eq] at y'; exact .inr ⟨_, y, by simp [y']⟩
  generalize ho : Prod.snd (L.prog.boot ..) = os at l nb ⊢; have eo : os = h.st.2.out := by subst hh ho; rfl
  clear ho; subst eo; clear hh e; generalize h.e.cfg G = g at *; obtain ⟨_, _, _, _, _⟩ := h; cases st
  exact close_q Λ X (x := none) r1 w1 lt l fin o m (ln.2.2.1 ▸ nofun) f nofun (p.boot w1 ⟨o, us, m⟩ r1.gl t1 t2 t3 (congrArg (map _) ln.1) ln.2.1 (fun y u => (ff y (t4 ▸ u)).2) f
    (ln.2.2.2.imp (t4 ▸ id) fun ⟨s, u, y⟩ => let ⟨V, a, b⟩ := sj s u; ⟨s.e, V, a, b, t4.trans (by subst hf; cases u; rfl), y⟩)) (X.mild q.le rfl (by simp [HushGames.put]) (.inl rfl) iw) fun y => nb (y.resolve_left (nomatch ·.2))
theorem BesideN.play (f : G.wf = true) (ld : ∀ {s t co x}, HushGames.Since s true t → HushGames.loud s x (L.prog.step s t co x) = true → B) (a : Play U G w) (nb : ¬HushGames.Twins w → B) : I w :=
  (HushGames.PrimChanges.ind (I := fun w => Rest p w none ∧ HushGames.TW G w ∧ ((¬HushGames.Twins w → B) → I w)) f ⟨Plug.rest Λ f .nil, ⟨nof, nof⟩, fun _ => X.nil⟩ (fun w v z ⟨r, tw, iw⟩ wi pr mo l fin => by
    have wv := pr.winv (fin.ins.le l) wi; have ci := pr.ci Λ.uq wi.ch r.ci; have pl := pr.le; have pr' := pr
    refine ⟨?_, mo.1 tw, fun nb => ?_⟩
    · cases pr with
      | soft a => exact r.soft Λ pl wi wv ci a.same.2.2.2.1 a.vault (p.soft a wi wv r.gl) a.same.2.2.1 a.hosts
      | feed a b c => exact feed_rest Λ r wi a b c l fin | boot a => exact boot_rest Λ r wi a l fin
      | @answer k co no c => obtain ⟨a, b, -⟩ := HushGames.answer_eq (E := G) (w := w) (k := k) (co := co) (no := no); generalize hv : HushGames.answer G w k co no = v at a b pl wv ci ⊢; exact r.soft Λ pl wi wv ci a.2.2.2.2.1 (by rw [a.2.2.2.2.2.2.1]; exact fun _ => id) (hv ▸ p.answer c wi l fin r.gl) a.2.2.2.1 (HushGames.hosts_e b)
      | @mine x y _ _ c u o sg d =>
        obtain ⟨a, b⟩ := HushGames.mine_e (E := G) (w := w) (c := x) (b := y); exact r.soft Λ pl wi wv ci a.2.2.2.2.1 (by rw [a.2.2.2.2.2.2.1]; exact fun _ => id)
          (p.mine pr' ⟨_, _, u, o, sg⟩ c ⟨⟨_, _, u, o⟩, wi.ch _ c⟩ (fun e m => HushGames.under_sfx Λ.uq (U.ch_drop _ (wi.ch e m)) (wi.ch _ c) (d e m)) wi r.ci l fin r.gl) a.2.2.2.1 (HushGames.hosts_e b)
    have iw := iw fun n => nb fun t => n fun a x b y => t a (pl.snaps x) b (pl.snaps y)
    have fd {i co x h} (a : w.hosts[i]? = some h) (b : Pre G w h x) (c : U.word co) (e : v = HushGames.feed G i co w x) : I v := by
      subst e; exact feed_q Λ X r wi a b c l fin iw (·.elim (fun y => ld (y.1 ▸ (show HushGames.Since h.st h.began w.now from (tw.1 _ (mem_map_of_mem (mem_of_getElem? a))).1)) y.2) nb)
    rcases mo.2 with fm | ⟨_, _, _, _, a, b, c, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, a⟩; rotate_left; exact fd a b c e; exact boot_q Λ X r wi a l fin iw nb
    cases pr with
    | soft a => exact X.soft a fm iw | feed a b c => exact fd a b c rfl | boot a => exact boot_q Λ X r wi a l fin iw nb
    | @answer k co no => exact X.mild pl (congrArg (·.1) fm) (by rcases (HushGames.answer_eq (E := G) (w := w) (k := k) (co := co) (no := no)).2.2.2 with ⟨b, -⟩ | ⟨_, _, _, _, _, -, -, b⟩ <;> simp [b]) (.inl (congrArg (·.2) fm)) iw
    | mine => exact X.mild pl (congrArg (·.1) fm) (congrArg length HushGames.mine_eq.1) (.inl (congrArg (·.2) fm)) iw) a).2.2 nb
omit X in
theorem Beside.play (X : Beside p B I) (f : G.wf = true) (ld : ∀ {s t co x}, HushGames.Since s true t → HushGames.loud s x (L.prog.step s t co x) = true → B) (a : Play U G w) (nb : ¬HushGames.Twins w → B) : I w := X.n.play Λ f ld a nb
end LedgerRules.ConsentProgram
