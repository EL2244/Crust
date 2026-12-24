import WalletProgram.OnceNewPlan
import WalletProgram.OnceProgramStep
/-! The game ONCE. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre Play Eqv emit LawN actOf scr)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {A : Prop} (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G)
  {w v z : World L.prog} {e e' : HE L.prog} {V : List E.I} {h : HushGames.Host L.prog} {i : Nat}
theorem Hq.le (x : Le w v) (p y) : Hq S U G w p y → Hq S U G v p y := fun ⟨m, g, k, a, rd, d, f, b, c, ⟨q, r, s, t, u, o, n⟩, j⟩ => ⟨x.chains.subset m, g, k, a, rd, d, f, b, c, ⟨q, r, s, t.le x, u, o.trans x, n⟩, j⟩
theorem Old.to (x : Le w v) (a : e'.mix = e.mix) (b : e.know ⊆ e'.know) {p} (o : Old w e p) : Old v e' p := ⟨x.asked o.1, fun m => b (o.2 (a ▸ m))⟩
theorem KO.to {l l'} (k : KO S U A w e l) (x : Le w v) (s : e'.st = e.st) (a : e'.mix = e.mix) (b : e.know ⊆ e'.know)
    (n : ∀ k ∈ e.st.2.s.sig.kv, ∀ p ∈ e.st.2.s.sig.pl, Nw A w e e.st.2 l k p → Old v e' p ∨ Nw A v e' e.st.2 l' k p) : KO S U A v e' l' :=
  ⟨s ▸ k.sure, s ▸ k.fa, s ▸ fun t f m q u => (k.fs t f m q u).to x a b, s ▸ fun y t p u => (k.pl y t p u).elim (fun o => .inl (o.to x a b)) (n y t p u)⟩
theorem asked_e (r : v.recs.map (·.e) = w.recs.map (·.e)) : v.asked = w.asked := by
  funext i m; have (u : World L.prog) : u.asked i m = (u.recs.map (·.e)).any fun r => r.use && r.id == i && L.prog.about r.q == m := by rw [any_map]; rfl
  rw [this, this, r]
theorem Nw.to {g} {t : Host L g} {l l' k p} (a : v.acts = w.acts) (c : v.chains = w.chains) (r : v.recs.map (·.e) = w.recs.map (·.e)) (b : e'.armed = e.armed) (s : l' ⊆ l) (d : ∀ y ∈ l, Dull y ∨ y ∈ l') (n : Nw A w e t l k p) : Nw A v e' t l' k p := by
  unfold Nw; rw [a, c, asked_e r, b]; exact ⟨let ⟨y, m, u⟩ := n.1; ⟨y, (d y m).resolve_left u, u⟩, fun y m => n.2.1 y (s m), n.2.2⟩
theorem GO.to (g : GO S U G A w) (x : Le w v) (c : v.chains = w.chains) (a : .once ∈ v.alarm → .once ∈ w.alarm) (r : v.recs.map (·.e) = w.recs.map (·.e)) : GO S U G A v :=
  ⟨fun t => mt a (g.al t), g.rn.of fun _ m _ => r ▸ mem_map_of_mem m, g.sb.to x (fun _ m => .inl (c ▸ m)) fun _ m => .inl (r ▸ mem_map_of_mem m), g.ur.same x (Hq.le x) (by simpa using congrArg length r)⟩
theorem KO.disk (k : KO S U A w e []) : ∀ f ∈ (L.prog.disk e.st).1, FO S U f ∧ ∀ q ∈ f.2.2.2.1, Old w e q.id := fun f u => by
  obtain ⟨-, a, b, c⟩ := k; generalize e.st = s at a b c u; obtain ⟨g, h⟩ := s; simp only [Link.prog, State.disk] at u a b c; cases x : h.s.core <;> rw [x] at u; exact ⟨a.1 f u, b (kv_none.2 x) f u⟩
  cases mem_singleton.1 u; exact ⟨fun q t => a.2 _ (kv_mem x) _ (mem_map_of_mem t), fun q t => (c _ (kv_mem x) _ (mem_map_of_mem t)).resolve_right fun n => by simpa using n.1⟩
include Λ O
theorem KO.emit {co x y l} (a : Hot S U G z w i h V) (le : Le (emit G i co w y) z) (f : Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a)
    (go : GO S U G A w) (kl : KL S U G w h.e (y :: l)) (k : KO S U A w h.e (y :: l)) : GO S U G A (emit G i co w y) ∧ ∀ t ∈ (emit G i co w y).hosts[i]?, KO S U A (emit G i co w y) t.e l := by
  have fm := HushGames.emit_fm (E := G) i co w y; have wv := fm.le; obtain ⟨t, ht, fx, -⟩ := ((HushGames.emit_ef (E := G) (co := co) a.at' y).1.get a.at').1
  have kt (b : h.ln.know ⊆ t.ln.know) (n) : ∀ t ∈ (HushGames.emit G i co w y).hosts[i]?, KO S U A (HushGames.emit G i co w y) t.e l := fun _ u => by cases ht.symm.trans u; exact k.to wv (congrArg HE.st fx :) (congrArg HE.mix fx :) b n
  by_cases n : ∀ m j q, y ≠ .ask m j q
  · obtain ⟨p, q, r⟩ := HushGames.emit_once (E := G) (co := co) a.at' n; refine ⟨go.to wv fm.same.2.1 p (by rw [q]), kt (r t ht ▸ fun _ => id) fun _ _ _ _ o => .inr ?_⟩
    have d := (o.2.1 y mem_cons_self).resolve_right fun ⟨_, _, _, e⟩ => n _ _ _ e
    exact o.to fm.same.2.2.2 fm.same.2.1 (by rw [q]) ((HushGames.emit_rest a.at' ⟨n, by rintro _ _ rfl; exact d⟩).2 t ht) (subset_cons_self ..) fun y m => (mem_cons.1 m).imp_left fun e : y = _ => e ▸ d
  simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m, j, q, rfl⟩ := n; have dr := @Hot.drew _ _ _ _ _ _ _ _ _ _ _ a co m j q
  have ee : HushGames.emit G i co w (.ask m j q) = HushGames.onAsk G w i h ((w.chain (L.prog.tip h.st)).getD []) co m j q := by unfold HushGames.emit; rw [a.at']
  obtain ⟨al, ⟨r, r1, r2, r3, r4⟩, kn⟩ := HushGames.ask_once (E := G) (m := m) (id := j) (q := q) (c := (w.chain (L.prog.tip h.st)).getD []) (co := co) a.at'; rw [← ee] at al r1 kn; obtain ⟨k1, kn'⟩ := kn t ht; clear kn
  have gt (b : A → .once ∈ (HushGames.emit G i co w (.ask m j q)).alarm → .once ∈ w.alarm) (c : r.use = true → Hq S U G w (HushGames.pre w w.recs.length) r.k.2) : GO S U G A (HushGames.emit G i co w (.ask m j q)) :=
    ⟨fun t => mt (b t) (go.al t), go.rn.of fun s u y => (mem_append.1 (r1 ▸ u)).elim mem_map_of_mem fun u => by simp [mem_singleton.1 u, HushGames.Rec.yes, r4] at y,
      go.sb.to wv (fun _ m => .inl (fm.same.2.1 ▸ m)) fun s u => (mem_append.1 (r1 ▸ u)).imp mem_map_of_mem fun u s' o => by
        cases mem_singleton.1 u; obtain ⟨p, y, o1, o2⟩ := dr le (r3 ▸ o); exact ⟨p, (congrArg (·.2.2.2.1) r2).trans o1, y, (show r.q = q from congrArg (·.2.2.1) r2) ▸ o2⟩,
      go.ur.le wv (Hq.le wv) fun n s o u us => by
        rw [r1, getElem?_append_right o] at u; have : n = w.recs.length := by have := (List.getElem?_eq_some_iff.1 u).1; simp at this; omega
        subst this; simp at u; subst u; rw [wv.pre (Nat.le_refl _)]; exact (c us).le wv⟩
  have no (n : ∀ x a b d, actOf G w h m j q ≠ some (.pay x a b d)) (p : ∀ r x, q.2 ≠ .press r x) := And.intro (gt (fun _ t => (al t).resolve_right fun ⟨_, _, _, _, _, _, _, e, _⟩ => n _ _ _ _ e) fun t => by
    have := (congrArg (·.1) r2).symm.trans t; dsimp only at this; split at this; exact absurd ‹_› (n _ _ _ _); cases this) (kt k1 fun _ _ _ _ o => by obtain ⟨_, _, _, ⟨⟩⟩ := (o.2.1 _ mem_cons_self).resolve_left id; exact absurd rfl (p _ _))
  cases f with
  | dull d => exact d.elim
  | key p _ s => exact no (fun _ _ _ _ t => (HushGames.actOf_mem t).2 (kl.1 s)) fun _ _ e => by cases e; exact p
  | shw p => exact no (fun _ _ _ _ t => nomatch (HushGames.actOf_mem t).1.symm.trans (ac _ _ _ _ p)) nofun
  | @press k0 p _ d a' rd lt pm md cd =>
    have ab : L.prog.about (h.st.1.grp, .press p.1 (E.req a' k0.1 p.2.2 rd d)) = _ := (Λ.P.about ..).1; rw [ab] at al kn'
    obtain ⟨c, c1, c2, c3, -⟩ := a.fresh Λ lt; rw [c2] at al r2; have ua := (a.fin.ins.le a.le).act
    have only {f} (u : f ∈ h.st.2.s.sig.pl) (o : Nw A w h.e h.st.2 (.ask m (L.unaid p.2.1) (h.st.1.grp, .press p.1 (E.req a' k0.1 p.2.2 rd d)) :: l) k0 f) : f = p := by
      obtain ⟨_, _, _, e⟩ := (o.2.1 _ mem_cons_self).resolve_left id; exact a.j.m.inv.sig.fn _ u _ pm (by injection e with _ _ e; injection e with _ e; injection e with e; exact e.symm)
    refine ⟨gt (fun hA t => (al t).resolve_right fun ⟨t1, t2, t3, _, _, _, _, t4, y, t5, t6, s, t7, t8⟩ => ?_) fun _ => r2 ▸ ⟨c1, _, k0.1, a', rd, d, p, rfl, rfl,
      ⟨(a.j.m.key _ lt.1).1, (((kl.2.pl _ lt.1).1 p pm).2.elim (·.1) (·.1)), k.fa.2 _ lt.1 p pm, a.j.m.blt lt.1 pm, w, .refl w, a.wi, h.e, (a.j.m.keys Λ a.wi a.j.own lt.1).1, OnceProperty.accs_sub a.j.own⟩, cd,
      fun u o => (a.j.m.tie a.wi lt.1 md o).2.2.imp_right fun ⟨l, x, _, y⟩ => ⟨⟨l, x, y⟩, (a.j.m.tie a.wi lt.1 md o).1⟩,
      fun np => Nw.fst Λ a lt pm kl ((k.pl _ lt.1 p pm).resolve_left fun o => np (HushGames.pre_asked.2 o.1)) c1 c3 np⟩, kt k1 fun _ u f fm o => .inl ?_⟩
    · obtain ⟨n, n1, n2⟩ := Nw.duty Λ O a go hA lt kl (k.fa.2 _ lt.1) ((k.pl _ lt.1 p pm).resolve_left fun o => t1 (o.2 t2)) (fun f u ne => ((k.pl _ lt.1 f u).resolve_right (ne <| only u ·)).2 t2) c1 c3 t1 t3 (HushGames.actOf_mem t4).1 t5 t6 t7
      exact t8 n n1 ((Λ.P.about ..).2 ▸ n2 : n ∈ L.ins _)
    · cases lt.1.symm.trans u; cases only fm o; obtain ⟨-, -, n, _, _, _, _, _, _, _, _, _, ar, o1, o2, -, -, o3, -⟩ := o; cases show L.unaid p.2.1 = n by rw [o2, Λ.C.aid (ua _ _ o1)]
      rw [HushGames.Host.e, find?_map] at o3; obtain ⟨ar, o3, -⟩ := Option.map_eq_some_iff.1 o3; have o3 : h.armed.find? (·.id == L.unaid p.2.1) = some ar := o3
      generalize hq : (h.st.1.grp, Req.press ..) = q at *
      have us : actOf G w h m (L.unaid p.2.1) q = w.acts[L.unaid p.2.1]? := by
        unfold actOf; rw [if_neg, o3]; rfl; unfold HushGames.keyS; cases s : scr G w h m q; simp [o3]
        rename_i s'; obtain ⟨_, _, -, t⟩ := dr le s; subst hq; have := Λ.K.kind t; cases s' <;> first | exact this.elim | simp
      rw [us, o1] at r2 kn'; simp only [Prod.mk.injEq] at r2; exact ⟨any_eq_true.2 ⟨r, r1 ▸ mem_append_right _ mem_cons_self, by rw [r2.1, r2.2.1, show r.q = q from congrArg (·.1) r2.2.2, ab]; simp⟩, fun _ => kn' rfl⟩
include Nm
/-- ONCE at a block: two txids of one act on one chain only by its excuse -/
theorem GO.mine (g : GO S U G A w) (wi : WInv U G w) (ci : CI w) (ua : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a) {b c} (s : ∃ t s, U.blk c b t ∧ N.ok c b t = some s ∧ HushGames.sigOk G w s = true) (m : c ∈ w.chains) (u : U.ch (b :: c))
    (d : ∀ e ∈ w.chains, e.drop N.fin <:+ c) : ∀ x ∈ mined (b :: c), ∀ y ∈ mined (b :: c), HushGames.onceOk w x y = true := fun x p y q =>
  HushGames.once_ok g.ur (fun _ _ ⟨a, _, _, _, _, _, f, e, n, _, _, _, o⟩ => ⟨a, by rw [show L.prog.about _ = _ from (congrArg L.prog.about e).trans (Λ.P.about ..).1]; exact fun t => (o (by rw [n] at t; exact t)).2⟩) Nm wi g.rn u (fun e m => (d e m).trans (suffix_cons ..)) (fun id x a b' c' sx t mt e => by
    obtain ⟨j, -, r, r1, r2, -, r3⟩ := (HushGames.pre_asked (y := (id, x))).2 a; obtain ⟨-, _, k, _, _, _, f, (e0 : r.q = _), -, ⟨k1, k2, k3, -, w0, k4, k5, e', k6, k7⟩, -⟩ := g.ur j r r1 r2
    obtain ⟨_, s', s1, s2, s3⟩ : ∃ t s, U.blk c' b' t ∧ N.ok c' b' t = some s ∧ HushGames.sigOk G w s = true := (suffix_cons_iff.1 sx).elim (fun o => by cases o; exact s) fun o => g.sb.box _ _ (ci.sfx c m _ o)
    have ch : U.ch (b' :: c') := by obtain ⟨l, o⟩ := sx; have := U.ch_drop l.length u; rwa [← o, drop_left] at this
    obtain ⟨c1, y, my, J, n, l, z⟩ := O.node k1 (fun y u => by rw [k6] at u; obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact k5.hon (k7 u')) k2 k3 ch.2 s1 s2 mt (by rw [e, ← show _ = x from r3, e0]; exact (Λ.P.about ..).1)
    rw [k6] at my; obtain ⟨y, my', rfl⟩ := mem_map.1 my
    have : y ∈ HushGames.accs G w := (mem_append.1 (k7 my')).elim (mem_append_left _) fun o => mem_append_right _ <| by
      obtain ⟨x, x1, x2⟩ := mem_flatMap.1 o; obtain ⟨n, x3, rfl⟩ := mem_map.1 x2; exact mem_flatMap.2 ⟨x, x1, mem_map_of_mem (Option.mem_toList.2 (HushGames.key_mono Λ.A k5 wi k4.ap x1 (Option.mem_toList.1 x3)))⟩
    exact e ▸ HushGames.till_of Λ.A wi ua ch s3 this mt c1 n l z) p q
include Sg
def plugO (p : Plug S U G) (ar : A → ∀ {w e V}, p.R w e V → Armd e V) : Plug S U G where
  Gl w := p.Gl w ∧ GO S U G A w; F w f := p.F w f ∧ FL S U w f ∧ FO S U f; R w e V := p.R w e V ∧ KL S U G w e [] ∧ KO S U A w e []; K w e V l := p.K w e V l ∧ KL S U G w e l ∧ KO S U A w e l
  nil := ⟨p.nil, fun _ => not_mem_nil, fun _ m => (nomatch m), ⟨fun _ m => (nomatch m), by simp⟩, fun _ _ m => nomatch m⟩
  fle a h := ⟨p.fle a h.1, h.2.1.le a, h.2.2⟩
  rle a b c h := ⟨p.rle a b c h.1, h.2.1.le a, h.2.2.to a rfl rfl (fun _ => id) fun _ _ _ _ n => by simpa using n.1⟩
  eqv a := ⟨.imp (p.eqv a).1 (·.to a.le a.same.2.1 (fun m => (a.alarm _ m).resolve_right (by simp)) a.same.2.2.2.2.1),
    fun h => ⟨(p.eqv a).2 h.1, h.2.1.le a.le, h.2.2.to a.le rfl rfl (fun _ => id) fun _ _ _ _ n => .inr (n.to a.same.2.2.2.1 a.same.2.1 a.same.2.2.2.2.1 rfl (fun _ => id) fun _ => .inr)⟩⟩
  soft a b c := .imp (p.soft a b c) fun g => ⟨fun t m => (a.alarm _ m).elim (g.al t) nofun, HushGames.Prim.rn (.soft a) g.rn, g.sb.to a.le (fun _ m => .inl (a.same.1 ▸ m)) fun r m => by
    obtain ⟨l, e, q⟩ := a.recs; exact (mem_append.1 (e ▸ mem_map_of_mem m)).imp_right fun m s u => (nomatch (q r.e m).2.2.2.symm.trans u), g.ur.soft a (Hq.le a.le)⟩
  answer c wi l f := .imp (p.answer c wi l f) fun g => ⟨fun t m => (HushGames.answer_eq.2.2.1 _ m).elim (g.al t) nofun, HushGames.Prim.rn (.answer c) g.rn, g.sb.answer wi (f.ins.le (HushGames.answer_le.trans l)).rq' c, g.ur.same HushGames.answer_le (Hq.le HushGames.answer_le) HushGames.answer_len⟩
  mine q s m u d wi ci l f := .imp (p.mine q s m u d wi ci l f) fun g => ⟨fun t x => (HushGames.mine_once x).elim (g.al t) (· (g.mine Λ O Nm wi ci (f.ins.le (q.le.trans l)).act s m u d)), q.rn g.rn,
    g.sb.to q.le (fun _ x => (mem_append.1 (HushGames.mine_eq.2.2.1 ▸ x)).imp_right fun x _ _ e => by cases (mem_singleton.1 x).symm.trans e; exact s) fun _ x => .inl (mem_map_of_mem (HushGames.mine_eq.1 ▸ x)), g.ur.same q.le (Hq.le q.le) (congrArg length HushGames.mine_eq.1)⟩
  disk j r f m := ⟨p.disk j r.1 f m, r.2.1.disk f m, (r.2.2.disk f m).1⟩
  boot wi j g n s c a sh f o h x y := ⟨p.boot wi j g.1 n s c a sh (fun t m => (f t m).1) o (h.imp_right fun ⟨s, V, a, b, c⟩ => ⟨s, V, a, b.1, c⟩) x y,
    KL.boot Λ wi j n a (fun t m => (f t m).2.1) (h.imp (·.1) fun ⟨s, V, a, b, c, d⟩ => by simp only [Prod.mk.injEq] at d; exact ⟨s, V, a, b.2.1, c, d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩) x y _,
    .inl s, ⟨fun t m => (f t m).2.2, fun _ u => nomatch (kv_none.2 n).symm.trans u⟩, fun _ t m q u => ⟨((f t m).2.1 q u).2.2, fun mx => h.elim (fun h => by simp [h.2.2.2 mx] at m) fun ⟨s, V, a, b, c, d⟩ => by
      simp only [Prod.mk.injEq] at d; exact d.2.2.2.1 ▸ ((b.2.2.disk t (c ▸ m)).2 q u).2 (d.2.2.2.2.2.2.2 ▸ mx)⟩, fun _ u => nomatch (kv_none.2 n).symm.trans u⟩
  step l f s g j r pre bk := fun cx m => let ⟨V, a, b, c⟩ := p.step l f s g.1 j r.1 pre bk cx m; let ⟨_, _, _, d⟩ := KL.step Λ Sg j r.2.1 pre bk cx m
    ⟨V, a, b, fun x y => ⟨c x y, d x y, KO.step Λ j r.2.2 (ar · r.1) pre bk cx m x y⟩⟩
  emit a l f c g k := have x := p.emit a l f c g.1 k.1; have y := KO.emit Λ O a l f c g.2 k.2.1 k.2.2; ⟨⟨x.1, y.1⟩, fun t m => ⟨x.2 t m, k.2.1.emit Λ a l f c t m, y.2 t m⟩⟩
  done k := ⟨p.done k.1, k.2⟩
/-- ONCE, on a plug that keeps Armd -/
theorem once_of (p : Plug S U G) (ar : ∀ {w e V}, p.R w e V → Armd e V) (f : G.wf = true) (a : Play U G w) : .once ∉ w.alarm := ((plugO (A := True) Λ Sg O Nm p fun _ => ar).play Λ f a).2.al trivial
/-- ONCE at a block alone, with no use of CONSENT -/
theorem once_mined (f : G.wf = true) (a : Play U G w) {b c t s} (m : c ∈ w.chains) (u : U.blk c b t) (o : N.ok c b t = some s) (g : HushGames.sigOk G w s = true) (d : ∀ e ∈ w.chains, HushGames.under (e.drop N.fin) c = true) :
    ∀ x ∈ mined (b :: c), ∀ y ∈ mined (b :: c), HushGames.onceOk w x y = true := have r := Plug.rest (p := plugO (A := False) Λ Sg O Nm (keysP Λ) nofun) Λ f a; have i := a.winv f
  r.gl.2.mine Λ O Nm i r.ci a.acts ⟨t, s, u, o, g⟩ m ⟨⟨t, s, u, o⟩, i.ch c m⟩ fun e n => HushGames.under_sfx Λ.uq (U.ch_drop _ (i.ch e n)) (i.ch c m) (d e n)
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.once_of
#print axioms LedgerRules.ConsentProgram.once_mined
