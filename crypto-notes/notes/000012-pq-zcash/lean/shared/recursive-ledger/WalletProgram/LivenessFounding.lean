import WalletProgram.KeyPhaseEnds
import WalletProgram.FoundingLaws
/-! Founding: all members honest and on, no replayed part, no enrolment asked by a lying host. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step Kf
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {U : Univ L.prog} {G : HushGames.Env N} {w v z : World L.prog} {γ : Grp N} (F : LawFd L U G γ) {g : Cfg N} {s : KS (L.env g)}
/-- a host of the group holds only the members' parts for this group -/
def LawFd.CleanL : Prop := ∀ g (b : Host L g), U.st ⟨g, b⟩ → g.grp = γ.gp → ∀ x ∈ b.s.parts, x.2 = if x.1.2 then F.sh x.1.1 else F.lf x.1.1
abbrev LawFd.R := E.ros2 F.R1 ((range γ.mem.length).map F.sh)
abbrev LawFd.a := N.avk (N.many (L.ro γ.gp F.R))
def Whl (s : KS (L.env g)) (r : E.Ro) : Prop := ∃ y l, (s.got false).bind (L.fn g).ros1 = some y ∧ s.got true = some l ∧ r = E.ros2 y l
def FI (s : KS (L.env g)) : Prop := s.found = true → g.grp.isSome ∧ ∀ r ∈ s.en.ros, Whl s r
def En (w : World L.prog) (q : Gp N × Req E) : Prop := ∀ y, q.2 = .enrol y → ∃ x ∈ q.1, x.1 = γ.label → q.1 = γ.gp ∧ (NoLie w γ → N.avk (N.many (L.ro γ.gp y)) = F.a)
structure FWf (w : World L.prog) : Prop where (hs : ∀ h ∈ w.hosts ++ w.snaps, FI h.ks ∧ ∃ s ∈ w.snaps, s.st = h.st) (en : ∀ r ∈ w.recs, r.lie = false → En F w r.q)
variable {F}
theorem mapM_eq {α β} {f : α → Option β} {k : α → β} : ∀ {l : List α} {r}, l.mapM f = some r → (∀ a, ∀ y ∈ f a, y = k a) → r = l.map k
  | [], _, h, _ => by cases h; rfl
  | a :: l, _, h, c => by simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨y, p, t, q, rfl⟩ := h; rw [c a y p, mapM_eq q c]; rfl
theorem got_eq (c : F.CleanL) {b : Host L g} (u : U.st ⟨g, b⟩) (e : g.grp = γ.gp) {t l} (h : b.s.ks.got t = some l) : l = (range γ.mem.length).map (if t then F.sh else F.lf) := by
  rw [mapM_eq (k := if t then F.sh else F.lf) h fun m y p => by obtain ⟨_, _, q, -⟩ := lookup_eq_some_iff.1 p; have := c g b u e ((m, t), y) (q ▸ mem_append_right _ mem_cons_self :); cases t <;> exact this]; simp [e, Grp.gp]
theorem r1_eq (c : F.CleanL) {b : Host L g} (u : U.st ⟨g, b⟩) (e : g.grp = γ.gp) {l} (h : b.s.ks.got false = some l) : (b.s.ks.got false).bind (L.fn g).ros1 = some F.R1 := by
  rw [h, got_eq c u e h]; unfold Link.fn; rw [e]; exact F.r1 _
theorem whl_eq (c : F.CleanL) {b : Host L g} (u : U.st ⟨g, b⟩) (e : g.grp = γ.gp) {r} : Whl b.s.ks r → r = F.R := fun ⟨_, _, p, q, t⟩ => by
  obtain ⟨_, x, -⟩ := Option.bind_eq_some_iff.1 p; cases p.symm.trans (r1_eq c u e x); rw [t, got_eq c u e q]; rfl
theorem Trq.fi {x r} (t : Trq s x r) : (FI s → FI r.1) ∧ ∀ m y, .enrol m y ∈ r.2 → Whl r.1 y ∧ s.found = true := by
  cases t with
  | @card j _ d =>
    obtain ⟨a, b, c, -⟩ := card_eq s j d; refine ⟨by simp only [FI, Whl, KS.got, a, b, c]; exact id, fun m y u => ?_⟩
    unfold KS.card at u; (repeat' split at u) <;> simp at u
  | @part j _ b d =>
    have f : ∀ m y, .enrol m y ∈ (s.part j b d).2 → (s.part j b d).1.en.ros = some y ∧ s.en.ros = none ∧ s.found = true := by
      unfold KS.part; split; simp; dsimp only; split <;> simp_all [offer_eq, toAll]
    obtain ⟨fd, ⟨e, -⟩ | ⟨-, n, -, -, ⟨y, l, c1, c2, c3, -⟩ | ⟨c, -⟩⟩⟩ := part_do s j b d
    · exact ⟨by rw [e]; exact id, fun m y u => by have := f m y u; rw [e] at this; simp_all⟩
    · exact ⟨fun a t => ⟨(a (fd ▸ t)).1, fun r u => ⟨y, l, c1, c2, Option.some.inj (u.symm.trans c3)⟩⟩, fun m r u => ⟨⟨y, l, c1, c2, Option.some.inj ((f m r u).1.symm.trans c3)⟩, (f m r u).2.2⟩⟩
    · exact ⟨fun a t => ⟨(a (fd ▸ t)).1, fun r u => nomatch (c ▸ n :).symm.trans u⟩, fun m y u => by have := f m y u; rw [c] at this; simp_all⟩
  | _ => exact ⟨id, nofun⟩
theorem NoLie.le (l : Le w v) (a : NoLie v γ) : NoLie w γ := fun r m x y => by
  obtain ⟨t, u, e⟩ := l.mem m; have e := e.2 (by rintro q; simp [Rec.yes, q] at y); have : t.e.lie = true → t.e.yes = true → ∀ a b c, t.e.scr ≠ _ := a t u; rw [e] at this; exact this x y
theorem En.le {q} (l : Le w v) (a : En F w q) : En F v q := fun y e => let ⟨x, p, r⟩ := a y e; ⟨x, p, fun u => (r u).imp_right (· ∘ .le l)⟩
theorem Qs.enrol {y r} (a : Qs s y r) {m id q R} (u : .ask m id q ∈ y.2) (e : q.2 = .enrol R) : q.1 = g.grp ∧ .enrol m R ∈ r.2 := by
  obtain ⟨_, _⟩ := q; cases e; obtain ⟨t, p, u⟩ := (a.mem rfl).1 u; cases t <;> simp [kout] at u; obtain ⟨rfl, -, rfl, rfl⟩ := u; exact ⟨rfl, p⟩
variable (Λ : LawsQ L U G) (mg : γ ∈ G.grps) (c : F.CleanL)
include Λ
theorem FWf.key (a : FWf F w) (i : WInv U G w) (n : NoLie w γ) {k} (h : γ.key w = some k) : N.avk k = F.a := by
  obtain ⟨x, f⟩ := i.key_full Λ.A.M h; obtain ⟨p, m⟩ := exists_mem_of_ne_nil _ x; obtain ⟨⟨g, q⟩, _, _, y, ap⟩ := f p m; obtain ⟨R, r1, r2, -⟩ := i.ap_key Λ.A ap; obtain ⟨⟨t, rfl⟩, lb⟩ := F.lab (i.ap ap).1
  obtain ⟨_, ap⟩ := ap; obtain ⟨r, u, e⟩ := mem_map.1 ap; replace e : r.q = (g, .enrol t) ∧ r.scr = _ ∧ r.ans = _ := ⟨congrArg (·.2.1) e, congrArg (·.2.2.1) e, congrArg (·.2.2.2.2) e⟩
  obtain ⟨x, x1, x2⟩ := a.en r u (Bool.eq_false_iff.2 fun l => n r u l (by simp [Rec.yes, e]) _ _ _ e.2.1) t (by rw [e.1]); rw [e.1] at x1 x2; obtain ⟨rfl, x3⟩ := x2 (lb x x1); cases r1; exact r2.symm.trans (x3 n)
include mg in
theorem gp_eq {h : WH L} (k : KH U G w h) (n : h.grp ≠ none) : ∃ x ∈ h.st.1.grp, x.1 = γ.label → h.g G = some γ ∧ h.st.1.grp = γ.gp := by
  obtain ⟨δ, e⟩ := k.cases.resolve_left n; have c := (k.gr e).1.cfg; refine ⟨_, c, fun l => ?_⟩; have f := Λ.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, decide_eq_true_eq] at f
  cases nodup_inj f.1.2 _ (g_mem e) _ mg l; exact ⟨e, c⟩
include mg c
theorem FWf.prim (a : FWf F w) (k : KWq U G w) (wi : WInv U G w) (p : Prim U G w v) (l : Le v z) (f : HushGames.Fin U G z) : FWf F v := by
  have le := p.le; have he {h g : WH L} (e : g.st = h.st) (m : g ∈ w.hosts ++ w.snaps) : FI h.ks ∧ ∃ s ∈ v.snaps, s.st = h.st := by
    obtain ⟨x, t, y, u⟩ := a.hs g m; unfold HushGames.Host.ks; rw [← e]; exact ⟨x, t, le.snaps y, u⟩
  have sm (x : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e) (b : v.snaps = w.snaps) (d : ∀ r ∈ v.recs, r.lie = false → ∃ t ∈ w.recs, (t.lie, t.q) = (r.lie, r.q)) : FWf F v :=
    ⟨fun h m => (mem_append.1 m).elim (fun m => let ⟨_, x, y⟩ := x h m; he (congrArg HE.st y) x) fun m => he rfl (mem_append_right _ (b ▸ m)), fun r m u => by
      obtain ⟨t, x, y⟩ := d r m u; simp only [Prod.mk.injEq] at y; exact y.2 ▸ (a.en t x (y.1.trans u)).le le⟩
  have cl {u : World L.prog} {i h h' os} (o : ∀ j, j ≠ i → ∀ g ∈ v.hosts[j]?, g ∈ w.hosts) (n : v.hosts[i]? = some h') (s : v.snaps = w.snaps ++ [h']) (e : Emq G i u v h os) (y : ∀ r ∈ u.recs, r.lie = false → En F w r.q)
      (x : FI h'.ks) (b : ∀ m id q, .ask m id q ∈ os → En F w q) : FWf F v := by
    have x : FI h'.ks ∧ ∃ t ∈ v.snaps, t.st = h'.st := ⟨x, h', by simp [s], rfl⟩
    refine ⟨fun t m => ?_, fun r m u => .le le ?_⟩
    · rw [s, mem_append, mem_append, mem_singleton] at m; rcases m with m | m | rfl; rotate_left; exact he rfl (mem_append_right _ m); exact x
      obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; by_cases c : j = i; (subst c; cases n.symm.trans m; exact x); exact he rfl (mem_append_left _ (o j c t m))
    · obtain ⟨l, e1, e2, -⟩ := e.recs; exact (mem_append.1 (e1 ▸ m)).elim (y r · u) fun m => b _ _ _ (e2 r m).2.2
  cases p with
  | soft x =>
    refine sm x.hosts x.same.2.2.1 fun r m u => ?_; obtain ⟨l, e, c⟩ := x.recs; rcases mem_append.1 (e ▸ mem_map_of_mem m) with m | m
    · obtain ⟨t, m, e⟩ := mem_map.1 m; exact ⟨t, m, (congrArg (fun r => (r.lie, r.q)) e :)⟩
    · exact nomatch (c _ m).1.symm.trans u
  | mine => have e := mine_e (E := G) (w := w) (c := ‹_›) (b := ‹_›); exact sm (hosts_e e.2) e.1.2.2.2.1 fun r m _ => ⟨r, e.1.2.2.2.2.2.2.2.2 ▸ m, rfl⟩
  | @answer j co no =>
    have e := answer_eq (E := G) (w := w) (k := j) (co := co) (no := no); refine sm (hosts_e e.2.1) e.1.2.2.2.1 fun r m _ => ?_
    rcases answer_do (E := G) (w := w) (k := j) (co := co) (no := no) with ⟨x, -⟩ | ⟨t, p, x, -, -, ⟨_, _, y⟩, -⟩; exact ⟨r, x ▸ m, rfl⟩
    rcases mem_or_eq_of_mem_set (y ▸ m) with m | rfl; exact ⟨r, m, rfl⟩; exact ⟨t, mem_of_getElem? x, rfl⟩
  | @feed i co x h t pr _ =>
    obtain ⟨h', b', r, q⟩ := feed_ky Λ (b := h.st.2) t rfl (fun _ _ _ e => e ▸ pr) (k.at t) wi l f; obtain ⟨_, e, -⟩ := feed_em (E := G) (co := co) (x := x) t; have fi := q.tr.fi
    refine cl (fun j n g m => mem_of_getElem? (q.fed.oth j n ▸ m)) q.fed.new q.fed.snaps e a.en (by unfold HushGames.Host.ks; rw [q.st]; exact q.ks ▸ fi.1 (a.hs h (mem_append_left _ (mem_of_getElem? t))).1) fun m _ _ u y z => ?_
    obtain ⟨u1, u2⟩ := q.qs.enrol u z; obtain ⟨w1, w2⟩ := fi.2 m y u2; obtain ⟨x, x1, x2⟩ := gp_eq Λ mg (k.at t) fun n => by have := ((a.hs h (mem_append_left _ (mem_of_getElem? t))).1 w2).1; rw [((k.at t).one n).cfg.1] at this; cases this
    exact ⟨x, u1 ▸ x1, fun n => ⟨u1.trans (x2 n).2, fun _ => by rw [whl_eq (r := y) c (q.st ▸ (f.ins.st h' (l.snaps (by simp [q.fed.snaps]))).1) (x2 n).2 (q.ks ▸ w1)]⟩⟩
  | @boot _ i _ _ _ _ _ _ _ _ co m =>
    obtain ⟨h, old, tok, os, g, b, fl, fd, li, rfl, e1, e2, e3, ki, q, ff, -⟩ := boot_k Λ m k; have pa := put_at (E := G) (h := h) li; have lt := (List.getElem?_eq_some_iff.1 pa.1).1
    obtain ⟨h', d⟩ := close_cl (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := os) lt; have lv := d.lv; simp only [Host.lv, Prod.mk.injEq] at lv
    refine cl (fun j n g m => by rw [d.oth j n, put_inv li n] at m; exact mem_of_getElem? m) d.new d.snaps (close_em lt) (fun r m u => ?_) ?_ fun m _ _ u y z => ?_
    · obtain ⟨t, m, e⟩ := mem_map.1 (put_e ▸ mem_map_of_mem m); exact (show t.q = r.q from congrArg (·.q) e) ▸ a.en t m ((show t.lie = r.lie from congrArg (·.lie) e).trans u)
    · unfold HushGames.Host.ks; rw [show h'.st = _ from lv.2.1.trans e1]; dsimp only; rw [e2]; exact fun u => ⟨ff.2 u, by rw [ff.1 u]; nofun⟩
    · obtain ⟨u1, u2⟩ := q.enrol u z; dsimp only at u2; split at u2; simp at u2; split at u2; simp [toAll] at u2
      have fy : fl = some y := by simp [toAll] at u2; obtain ⟨_, e, _, -, -, rfl⟩ := u2; exact e
      obtain ⟨x, x1, x2⟩ := gp_eq Λ mg ki fun n => ‹¬_ = 1› (by have := (ki.one n).cfg.1; rw [e1] at this; simp [show g.grp = none from this])
      rw [e1] at x1 x2; refine ⟨x, u1 ▸ x1, fun n => ⟨u1.trans (x2 n).2, fun nl => ?_⟩⟩; have o := (ki.gr (x2 n).1).1.booted; unfold HushGames.Host.ks at o; rw [e1] at o; dsimp only at o; rw [e2] at o
      obtain ⟨k, k1, k2⟩ := (o y fy).resolve_left (by have := grp_wf Λ.wf mg; show ¬_ ≤ 0; omega); exact k2.symm.trans (a.key Λ wi nl k1)
theorem mid_fw (m : Mid U G z v) : FWf F v := (m.ind (I := fun w => KWq U G w ∧ FWf F w) Λ.wf ⟨kw0, fun _ m => absurd m not_mem_nil, fun _ m => absurd m not_mem_nil⟩ fun _ _ _ a i p l f => ⟨a.1.prim Λ i p l f, a.2.prim Λ mg c a.1 i p l f⟩).1.2
omit mg c
/-- each group with no hostile member has its law and clean parts -/
def Founds (U : Univ L.prog) (G : HushGames.Env N) : Prop := ∀ γ ∈ G.grps, γ.bad = 0 → ∃ F : LawFd L U G γ, F.CleanL
def fdOf : Fd U G where
  ok w n := ∃ γ ∈ G.grps[n]?, NoLie w γ ∧ ∃ F : LawFd L U G γ, F.CleanL
  anti l := fun ⟨γ, a, b, c⟩ => ⟨γ, a, b.le l, c⟩
  will := by
    rintro z w j n m p ⟨_, q⟩ h mz a e - fd ⟨γ, x, nl, F, c⟩ u ⟨r1, -, r⟩; obtain ⟨k, wi⟩ := mid_kw Λ mz; have mg := mem_of_getElem? x; have fw := mid_fw Λ mg c mz; obtain ⟨fi, t, t1, t2⟩ := fw.hs h (mem_append_left _ (mem_of_getElem? a))
    have us : U.st ⟨h.st.1, h.st.2⟩ := t2 ▸ ((mz.fin.ins.le mz.le).st t t1).1; have kg := ((k.at a).gr (who_grp e x).1).1; have mm := ((who_grp e x).2 ..).1 u; cases r1.trans kg.cfg
    have ph : p ∈ γ.hon := mem_filterMap.2 ⟨_, mem_of_getElem? mm, rfl⟩; have ap (id) : approves G w p id (.part γ.label) = true := any_eq_true.2 ⟨γ, mg, by simp [ph]⟩
    cases q <;> first | exact r.elim | dsimp only at r
    · exact absurd (kg.n.1.symm.trans r.1) (by have := grp_wf Λ.wf mg; omega)
    · exact let ⟨_, y⟩ := F.leaf mm; ⟨_, _, y, rfl, ap, nofun⟩
    · obtain ⟨_, y, -⟩ := Option.bind_eq_some_iff.1 r.2.2.2; cases r.2.2.2.symm.trans (r1_eq c us kg.cfg y); exact let ⟨_, y⟩ := F.share mm; ⟨_, _, y, rfl, ap, nofun⟩
    · cases whl_eq c us kg.cfg ((fi fd).2 _ r.2); obtain ⟨d, _, y, f⟩ := F.enrol mm
      exact ⟨_, _, y, by have := f h.st.1.born; rwa [← kg.cfg] at this, fun _ => any_eq_true.2 ⟨γ, mg, by simp [ph, Option.all_eq_true]; exact fun _ => fw.key Λ wi nl⟩, nofun⟩
  r1 := by
    rintro z w j n h mz a e ⟨γ, x, -, F, c⟩ u; obtain ⟨-, t, t1, t2⟩ := (mid_fw Λ (mem_of_getElem? x) c mz).hs h (mem_append_left _ (mem_of_getElem? a)); obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 u
    rw [r1_eq c (t2 ▸ ((mz.fin.ins.le mz.le).st t t1).1 : U.st ⟨h.st.1, h.st.2⟩) (((mid_kw Λ mz).1.at a).gr (who_grp e x).1).1.cfg u]; rfl
theorem Founds.fd (f : Founds U G) : ∀ w, Play U G w → ∀ h ∈ w.hosts, ∀ j ∈ h.grp, ∀ γ ∈ h.g G, h.file = false → AllOn G h → NoLie w γ → (fdOf Λ).ok w j := fun _ _ h _ j e γ x _ ⟨_, y, a⟩ n => by
  cases x.symm.trans y; refine ⟨γ, by simpa [HushGames.Host.g, Option.mem_def.1 e] using x, n, f γ (g_mem x) (count_eq_zero.2 fun u => ?_)⟩
  obtain ⟨m, u⟩ := mem_iff_getElem?.1 u; simpa [HushGames.Host.who, Option.mem_def.1 x, u] using (a m (List.getElem?_eq_some_iff.1 u).1).2
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.Founds.fd
