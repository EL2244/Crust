import WalletProgram.LineKnowledge
/-! SHOW and TOLD. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} (U : Univ P) (E : Env N) {w v : World P}
def Sgd (w : World P) : Prop := ∀ b c, b :: c ∈ w.chains → ∃ t s, U.blk c b t ∧ N.ok c b t = some s ∧ sigOk E w s = true
variable {U E}
theorem Sgd.le (a : Le w v) (e : v.chains = w.chains) (h : Sgd U E w) : Sgd U E v := fun b c m => let ⟨t, s, x, y, z⟩ := h b c (e ▸ m); ⟨t, s, x, y, a.sig z⟩
/-- what spends from an honest account was pressed for it -/
theorem Sgd.press (h : Sgd U E w) (L : LawL U E) (i : WInv U E w) (ci : CI w) {k x} (m : k ∈ accs E w) : ∀ c ∈ w.chains, x ∈ spentBy k.1 0 c → ∃ z ∈ w.pressed x, z.2.src = N.avk k.1
  | b :: c, u, o => by
    have mc := ci.sfx _ u _ (suffix_cons ..); refine (mem_append.1 o).elim (fun o => ?_) (h.press L i ci m c mc)
    obtain ⟨y, o', rfl⟩ := mem_map.1 o; obtain ⟨my, p⟩ := mem_filter.1 o'; obtain ⟨e, me, p⟩ := any_eq_true.1 p; obtain ⟨t, s, a1, a2, g⟩ := h b c u
    obtain ⟨-, J, n, l, a⟩ := L.node (i.ch c mc) a1 a2 (i.hon m) my me p
    have := i.quo L i.wf m n l fun j v => (a j v).imp_right fun ⟨vk, x, q, r⟩ => ⟨vk, x, by simpa [sigOk] using all_eq_true.1 g _ q, r⟩
    obtain ⟨_, -, q⟩ := countP_pos_iff.1 (Nat.lt_of_lt_of_le (i.acc L i.wf m).2.2.1 this); obtain ⟨z, q, r⟩ := any_eq_true.1 q; exact ⟨z, q, by simpa using (Bool.and_eq_true_iff.1 r).2⟩
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI credit Book Pre emit Play Qt Hk)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} (Λ : Laws L S U G) (Sg : LawS S U G) {w v z : World L.prog} {e s : HE L.prog} {V : List E.I}
theorem look_map {α β γ} [DecidableEq β] {f : α → β} {t : α → γ} {a} : ∀ {l : List α}, a ∈ l → (∀ b ∈ l, f b = f a → b = a) → (l.map fun y => (f y, t y)).lookup (f a) = some (t a)
  | b :: l, m, h => by
    by_cases e : f b = f a; rw [h b mem_cons_self e]; simp
    rw [map_cons, lookup_cons, beq_false_of_ne (Ne.symm e)]; exact look_map ((mem_cons.1 m).resolve_left fun x => e (x ▸ rfl)) fun c u => h c (mem_cons_of_mem _ u)
theorem stamp_any {Y : Sys} {α} [DecidableEq α] {f : Y.B → List α} {t} : ∀ {ch}, (stamp f ch).any (·.1 = t) = true ↔ ∃ b ∈ ch, t ∈ f b
  | [] => by simp [stamp] | b :: ch => by rw [stamp, any_append, Bool.or_eq_true, stamp_any]; simp
include Λ
theorem KL.boot (wi : WInv U G w) (j : J S U G w e []) (n : e.st.2.s.core = none) (a : e.armed = []) (f : ∀ f ∈ e.st.2.fs, FL S U w f)
    (h : e.know = [] ∨ ∃ s V, J S U G w s V ∧ KL S U G w s [] ∧ e.st.2.fs = (L.prog.disk s.st).1 ∧ e.own = s.own ∧ e.grp = s.grp ∧ e.born = s.born ∧ e.know = s.know) (x y l) : KL S U G w { e with got := x, gots := y } l := by
  refine ⟨fun _ => a, f, fun k u => (nomatch (kv_none.2 n).symm.trans u), fun _ => h.elim .inl fun ⟨s, V, i, k, p, e1, e2, e3, e4⟩ => ?_⟩
  have c : (s.st.1.grp, s.st.1.born) = (e.st.1.grp, e.st.1.born) := by rw [i.own.cfg, j.own.cfg]; simp only [HE.cfg, HE.g, e2, e3]
  have t {f} (m : Mine S U G w s s.st.1 f) : Mine S U G w { e with got := x, gots := y } e.st.1 f := ⟨m.1.trans c, by unfold HE.accs HE.g; dsimp only; rw [e1, e2]; exact m.2⟩
  have k := k.asked; have m := i.m; have o := i.own; dsimp only; rw [e4, p]; generalize s.st = r at k m o t; obtain ⟨g, b⟩ := r; simp only [Link.prog, State.disk]; cases c : b.s.core
  · exact (k.old (kv_none.2 c)).imp_right fun ⟨f, a, b, d⟩ => ⟨f, a, t b, d⟩
  · have u := kv_mem c; refine .inr ⟨_, rfl, t ⟨rfl, ⟨w, .refl w, ⟨wi, m.crd wi o u⟩, (m.keys Λ wi o u).1, m.grp Λ wi o u⟩, (m.top _ u).1⟩, ?_⟩
    have := (k.pl _ u).2; simp only [Sig.mx, State.sig, c] at this; exact this
theorem KL.emit {i co h x y l} (a : Hot S U G z w i h V) (le : Le (emit G i co w y) z) (f : Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a)
    (k : KL S U G w h.e (y :: l)) : ∀ t ∈ (emit G i co w y).hosts[i]?, KL S U G (emit G i co w y) t.e l := fun t m => by
  have wv := (HushGames.emit_fm (E := G) i co w y).le; obtain ⟨⟨-, r, r1, r2⟩, -⟩ := HushGames.emit_ef (E := G) (co := co) a.at' y
  have : t = r h := by rw [r1, Option.mem_def, getElem?_modify_eq, a.at'] at m; exact (Option.some.inj m).symm
  obtain ⟨r2, -, r3⟩ := r2 h; rw [← this] at r2 r3; have st : t.st = h.st := congrArg HE.st r2
  suffices ∀ n, Hk i h n (HushGames.emit G i co w y) → (∀ u ∈ n, h.st.2.s.sig.kv ≠ none ∧ (HushGames.emit G i co w y).asked u.1 u.2 = true ∧ ∃ p ∈ h.st.2.s.sig.pl, L.unaid p.2.1 = u.1 ∧ L.up (E.txid p.2.2) = u.2) →
      (∀ p ∈ h.st.2.s.sig.pl, ∀ m x, (∃ r ∈ h.armed, r.id = L.unaid p.2.1) → y = .ask m (L.unaid p.2.1) (h.st.1.grp, .press p.1 x) → (HushGames.emit G i co w y).asked (L.unaid p.2.1) (L.up (E.txid p.2.2)) = true) → KL S U G (HushGames.emit G i co w y) t.e l by
    by_cases n : ∀ m j q, y ≠ .ask m j q; exact this _ (HushGames.emit_hk a.at' y n).1 nofun fun _ _ _ _ _ e => absurd e (n _ _ _)
    simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m0, j, q, rfl⟩ := n; obtain ⟨-, ⟨c, c1, c2, c3⟩, u, u1, u2, u3⟩ := HushGames.ask_hk (E := G) (co := co) a.at' m0 j q
    have no (n : u ≠ true) (p : ∀ r x, q.2 ≠ .press r x) := this _ u1 (by simp [n]) fun _ _ _ _ _ e => by cases e; exact absurd rfl (p _ _)
    cases f with
    | dull d => exact d.elim
    | key p _ s => exact no (fun t => by obtain ⟨r, t, -⟩ := (u2 t).2.1; simp [map_eq_nil_iff.1 (k.1 s)] at t) fun _ _ e => by cases e; exact p
    | shw p => exact no (fun t => by obtain ⟨_, _, _, _, t⟩ := (u2 t).2.2; exact nomatch t.symm.trans (ac _ _ _ _ p)) nofun
    | @press k0 p _ d a' rd lt pm =>
      have ab : L.prog.about (h.st.1.grp, .press p.1 (E.req a' k0.1 p.2.2 rd d)) = _ := (Λ.P.about ..).1; rw [ab] at u1 u2
      refine this _ u1 (fun y t => ?_) fun p' pm' _ _ ar e => ?_
      · split at t; cases mem_singleton.1 t; exact ⟨fun n => (nomatch n.symm.trans lt.1), (u2 ‹_›).1, p, pm, rfl, rfl⟩; cases t
      · cases a.j.m.inv.sig.fn _ pm _ pm' (by injection e with _ _ e; injection e with _ e; injection e)
        have ui := a.fin.ins.le le; refine (u2 (u3 ar ((a.j.m.blt lt.1 pm).act Λ (ui.le wv).act).2 fun o o1 y y1 => ?_)).1
        have := Λ.K.kind (a.wi.drew (c3 ▸ ui.rq c c1 o (c2 ▸ o1)) ui.gen y1).1; cases e : y.1 <;> simp [e] at this ⊢
  intro n hk p q; obtain ⟨h1, h2⟩ := hk t m
  have ar {j} : (∃ a ∈ h.e.armed, a.1 = j) ↔ j ∈ h.armed.map (·.id) := by rw [← mem_map, HushGames.Host.e, map_map]; rfl
  refine ⟨fun s => ?_, ?_⟩
  · have : h.shown = none := by rw [show t.shown = none from s] at r3; cases o : h.shown; rfl; rw [o] at r3; split at r3 <;> cases r3
    rw [map_eq_nil_iff.1 (k.1 this)] at h1; exact map_eq_nil_iff.2 (map_eq_nil_iff.1 h1)
  show KK S U G _ t.e t.st.2 _; unfold Pend; rw [show t.e.st = h.st from st, st]
  refine k.2.to wv ⟨(congrArg HE.own r2 :), (congrArg HE.grp r2 :)⟩ ⟨rfl, rfl⟩ (fun _ _ f u => ?_) fun y u => (mem_append.1 (h2 u)).symm.imp_right (p y)
  rintro (o | ⟨o1, o2, o3, m, x, o4⟩); exact .inl (o.le wv); have o2 := ar.1 o2
  exact (mem_cons.1 o4).imp (fun o4 => ⟨o1, q f u m x (mem_map.1 o2) o4.symm⟩) fun o4 => ⟨o1, by rw [← h1] at o2; obtain ⟨r, a, b⟩ := mem_map.1 o2; exact ⟨_, mem_map_of_mem a, b⟩, fun y u => o3 y (mem_cons_of_mem _ u), m, x, o4⟩
include Sg
theorem KL.step {h b : HushGames.Host L.prog} {x co} (j : J S U G w h.e V) (k : KL S U G w h.e []) (pre : Pre G w h x) (bk : Book G w h x b) : let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x
    ∃ V, M S U G w b.e t V ∧ (∀ y ∈ t.out, Fact U G w b.e (some x) t y) ∧ ∀ a c, KL S U G w { b.e with st := ⟨_, t⟩, got := a, gots := c } t.out := fun cx m => by
  have sh : b.e.shown = h.shown := congrArg HE.shown bk.e
  obtain ⟨V', m', f, q, -⟩ := pstep Λ (Q := fun t _ => KK S U G w b.e t (fun k p => Asked U w k p ∨ IsNew x t p) ∧ ((∃ j y ag hd, x = .act j y ag hd) → t.s.sig.kv = h.st.2.s.sig.kv)) cx m
    (fun t p q _ => ⟨k.asked.to (.refl w) ⟨(congrArg HE.own bk.e :), (congrArg HE.grp bk.e :)⟩ ⟨q, (congrArg State.sig p :)⟩ (fun _ _ _ _ => .inl) fun y u => .inl ((congrArg HE.know bk.e :) ▸ u), fun _ => p ▸ rfl⟩)
    fun m1 _ q a _ μ m2 => ⟨q.1.mic Λ Sg cx (by
      rintro _ _ _ _ rfl k0 u d d1 d2; have := pre.2.2.2; rwa [tip_kv (s := h.st) u, ← d2, HushGames.chain_eq Λ.uq cx.wi.ch d1] at this) m1 m2 a μ q.2, fun u => by
      have r := q.2 u; obtain ⟨_, _, _, _, rfl⟩ := u; obtain ⟨s, u⟩ := Option.isSome_iff_exists.1 pre.2.2.1; obtain ⟨k0, u, -⟩ := j.m.shown s u
      obtain ⟨_, p, -, ⟨rfl, -⟩ | ⟨c, -⟩⟩ := μ.key a.no.1 k0 (r ▸ u); exact p.trans u.symm; exact absurd rfl (a.chain c _ _ _ _)⟩
  refine ⟨V', m', f, fun _ _ => ⟨fun n => ?_, q.to (.refl w) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun k0 u p t => .imp_right fun ⟨⟨_, _, _, _, _, _, r⟩, o⟩ => ⟨?_, ?_, fun y s n => ?_, o⟩) fun _ => .inl⟩⟩
  · have n' : h.shown = none := sh.symm.trans n; have := bk.armed; rw [k.1 n'] at this; refine this.trans ?_
    cases x <;> try simp
    exact nomatch (congrArg Option.isSome n').symm.trans pre.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, o, -⟩ := m'.blt u t; obtain ⟨c, u', rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨s, t', rfl⟩ := mem_map.1 t
    exact ⟨_, _, cx.u1, ⟨c, u', rfl⟩, ⟨s, t', rfl⟩, _, _, _, _, _, _, _, o⟩
  · rw [r] at bk; have : b.e.armed = _ :: _ := bk.armed; exact ⟨_, this ▸ mem_cons_self, rfl⟩
  · cases f y s with
    | dull d => cases y <;> first | exact d | exact n
    | «show» _ _ d => exact d _ _ _ _ _ _ _ (congrArg some r)
    | _ => exact n
omit Λ Sg in
variable (S U G) in
def GS (w : World L.prog) : Prop := (.show ∉ w.alarm ∧ (LawT S U G → .told ∉ w.alarm)) ∧ ∀ x ∈ w.dead, ∃ e ∈ w.chains, ∀ d, U.ch d → e.drop N.fin <:+ d → x ∉ mined d
omit Λ Sg in
theorem GS.qt (q : Qt w v) (c : w.chains ⊆ v.chains) (h : GS S U G w) : GS S U G v := ⟨⟨fun m => h.1.1 (q.2 _ m (.inl rfl)), fun t m => h.1.2 t (q.2 _ m (.inr rfl))⟩, fun x m => let ⟨e, a, b⟩ := h.2 x (q.1 ▸ m); ⟨e, c a, b⟩⟩
theorem GS.emit {i co h x y l} (a : Hot S U G z w i h V) (f : Fact U G w h.e x h.st.2 y) (k : KL S U G w h.e (y :: l)) (gs : GS S U G w) (sd : HushGames.Sgd U G w) : GS S U G (emit G i co w y) := by
  have wv := (HushGames.emit_fm (E := G) i co w y).le.chains.subset
  by_cases n : ∀ m j q, y ≠ .ask m j q; rotate_left
  · simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m, j, q, rfl⟩ := n; exact gs.qt (HushGames.ask_hk a.at' m j q).1 wv
  by_cases n' : ∀ t b s f l, y ≠ .show t b s f l; exact gs.qt ((HushGames.emit_hk a.at' y n).2 n') wv
  cases f with
  | dull d => cases y <;> first | exact d.elim | exact absurd nofun n'
  | @«show» k0 l0 lt pl =>
    clear n n' wv; obtain ⟨c, c1, c2, c3, c4, c5, bo⟩ := a.fresh Λ lt; have m : M S U G w h.e h.st.2 V := a.j.m; have hk := (m.key _ lt.1).1; have ch := a.wi.ch c c1; obtain ⟨v1, v2, -⟩ := m.view Λ a.wi lt.1 c1 c3
    have ky : S.ks k0.1 = (h.accs G w).map (·.1) := (m.keys Λ a.wi a.j.own lt.1).1
    have bn : h.st.1.born = h.born := congrArg Cfg.born a.j.own.cfg
    have ne : c ≠ [] := by obtain ⟨d, d1, d2, _, d3, -⟩ := ((m.key _ lt.1).2.2 lt.2.2.2.1).2; rw [Λ.uq c d ch (a.wi.ch d d1) (c3.trans d2.symm)]; rintro rfl; cases d3
    have cc : k0.2.1.chain = (keptOf L S h.st.1 k0.1 c).map (·.2) := by rw [v1, viewOf_eq]
    have hh : k0.2.1.held = (viewOf (S := (L.env h.st.1).sys) k0.1 (chOf L S h.st.1 c)).held := by
      rw [v1]; unfold keptOf; split; rotate_left; rfl; have := Λ.C.thin ‹_› hk ch; unfold View.held; rw [thin_box this.1 this.2]
    have wo (n a) : HushGames.worth G w h n a c = ids S k0.1 n a c := by simp only [HushGames.worth, ids, ky, filter_map, flatMap_map]; rfl
    obtain ⟨k1, k2⟩ := k.2.pl _ lt.1; have ua := (a.fin.ins.le a.le).act
    have ak (q) (u : q ∈ l0) := (k1 _ ((pl _).1 (mem_map_of_mem u))).imp_right fun o => o.resolve_right fun o => o.2.2.1 _ mem_cons_self trivial
    have tx (q) (u : q ∈ l0) : (k0.2.1.mined.any (·.1 = E.txid q.plan) = true → L.up (E.txid q.plan) ∈ mined c) ∧ (L.up (E.txid q.plan) ∈ mined (c.take (c.length - h.born)) → k0.2.1.mined.any (·.1 = E.txid q.plan) = true) := by
      have := Λ.C.txid hk ch bo (ak q u).2.1 (ak q u).1; rw [v1, viewOf_eq, stamp_any, ← bn]
      exact ⟨fun ⟨_, a, b⟩ => by obtain ⟨y, a', rfl⟩ := mem_map.1 a; exact this.1 ⟨y, a', b⟩, fun o => let ⟨_, a, b⟩ := this.2 o; ⟨_, mem_map_of_mem a, b⟩⟩
    generalize hf : map (fun y => (L.unaid y, fate k0.2.1.mined l0 y)) _ = fs
    have lk (q) (u : q ∈ l0) : fs.lookup (L.unaid q.aid) = some (fate k0.2.1.mined l0 q.aid) := hf ▸ look_map (mem_eraseDups.2 (mem_map_of_mem u)) fun b t o => by
      obtain ⟨r, t', rfl⟩ := mem_map.1 (mem_eraseDups.1 t); exact ((m.blt lt.1 ((pl _).1 (mem_map_of_mem t'))).act Λ ua).1.symm.trans ((congrArg L.aid o).trans ((m.blt lt.1 ((pl _).1 (mem_map_of_mem u))).act Λ ua).1)
    have fm (y) (u : y ∈ fs) : ∃ q ∈ l0, y = (L.unaid q.aid, fate k0.2.1.mined l0 q.aid) := by obtain ⟨_, t, rfl⟩ := mem_map.1 (hf ▸ u); obtain ⟨r, t', rfl⟩ := mem_map.1 (mem_eraseDups.1 t); exact ⟨r, t', rfl⟩
    have kn (y) (u : y ∈ h.ln.know) : (∃ q ∈ l0, L.unaid q.aid = y.1 ∧ L.up (E.txid q.plan) = y.2) ∨ ∃ e ∈ w.chains, e.drop N.fin <:+ c ∧ Shut U y.2 (e.drop N.fin) ∧ (y.2 ∈ mined c → fs.lookup y.1 = none) :=
      (k2 y u).2.imp (fun ⟨p, t, o⟩ => by obtain ⟨q, t', rfl⟩ := mem_map.1 ((pl p).2 t); exact ⟨q, t', o⟩) fun ⟨e, e1, e2, e3, e4⟩ =>
        have e3 := e3.shut Λ; have o := a.ci.under e1 c1 (v2 ▸ (m.top _ lt.1).2.2 lt.2.1 lt.2.2.2.1 ▸ e2)
        ⟨e, e1, o, e3, fun t => by cases r : fs.lookup y.1; rfl; obtain ⟨q, u, r⟩ := fm _ (look r); exact absurd (congrArg (·.1) r).symm (e4 (e3 c ch o t) q.id ((pl _).1 (mem_map_of_mem u)))⟩
    have dd (y) (u : y ∈ h.ln.know.filter fun y => (fs.lookup y.1).all (· == .dead) && !(mined c).contains y.2) : ∃ e ∈ w.chains, ∀ d, U.ch d → e.drop N.fin <:+ d → y.2 ∉ mined d := by
      obtain ⟨u, t⟩ := mem_filter.1 u; simp only [Bool.and_eq_true, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at t
      rcases kn y u with ⟨q, r, o, -⟩ | ⟨e, e1, e2, e3, -⟩; rotate_left; exact ⟨e, e1, fun d d1 d2 o => t.2 (HushGames.mined_sfx e2 (e3 d d1 d2 o))⟩
      rw [← o, lk q r, fate] at t; split at t <;> simp at t
    unfold HushGames.emit; rw [a.at']; dsimp only; rw [c2, Option.getD_some]; unfold HushGames.onShow; simp only [HushGames.ring_def, World.at]
    refine ⟨⟨?_, fun T => ?_⟩, fun x u => (mem_append.1 u).elim (fun u => by obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact dd y u') (gs.2 x)⟩ <;> dsimp only
    · rw [if_pos, if_pos (t := [])  (e := [HushGames.Game.show])]; split <;> simp [gs.1.1]
      · obtain ⟨h1, h2⟩ := Λ.C.held hk ch bo ne; obtain ⟨s1, s2⟩ := Λ.C.sent hk ch bo; rw [← hh] at h1 h2; rw [← cc, ky] at s1 s2; rw [bn] at h2 s1
        simp only [Bool.and_eq_true, all_eq_true, beq_iff_eq, wo, isPerm_iff, contains_iff_mem, mem_flatMap, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', any_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨c3.symm, c4.symm⟩, c5⟩, ?_⟩, by rw [ky, map_map] at h1; exact h1⟩, h2⟩, fun x ⟨y, t, o⟩ => s1 _ (mem_map_of_mem t) o⟩, fun x t => ?_⟩, fun y t => ?_⟩, fun y t => ?_⟩
        · have := m.grp Λ a.wi a.j.own lt.1; have o := a.j.own.own.1; have p := Sg.pos; unfold HushGames.Host.accs; change ∀ x ∈ h.g G, _ at this; cases r : h.g G
          · simp [HushGames.ones, getElem?_eq_getElem (show h.own < _ from o), p]
          · obtain ⟨_, t⟩ := Option.isSome_iff_exists.1 (this _ r); simp [HushGames.shared, t]
        · obtain ⟨_, o, r⟩ := s2 x t; obtain ⟨y, o', rfl⟩ := mem_map.1 o; exact ⟨y, o', r⟩
        · obtain ⟨q, u, rfl⟩ := fm y t; refine ⟨⟨lk q u, ?_⟩, .inl (.inl (by unfold fate; split <;> nofun))⟩; unfold fate; split; rotate_left; exact .inl nofun
          rename_i o; obtain ⟨r, o1, o2⟩ := any_eq_true.1 o; rw [Bool.and_eq_true, decide_eq_true_eq] at o2; exact .inr ⟨_, (tx r o1).1 o2.2, o2.1 ▸ (ak r o1).2.2⟩
        · by_cases o : y.2 ∈ mined (c.take (c.length - h.born)); rotate_left; exact .inl (.inl (by simpa using o))
          rcases kn y t with ⟨q, u, r1, r2⟩ | ⟨_, -, -, -, r⟩; rotate_left; exact .inr (by rw [r (by rw [← take_append_drop (c.length - h.born) c, mined, flatMap_append]; exact mem_append_left _ o)]; rfl)
          refine .inr ?_; rw [← r1, lk q u, fate, if_pos (any_eq_true.2 ⟨q, u, by simp only [decide_true, Bool.true_and]; exact (tx q u).2 (r2 ▸ o)⟩)]; rfl
      · refine all_eq_true.2 fun y u => ?_; obtain ⟨e, e1, e2⟩ := dd y u; simpa using e2 _ (a.wi.ch _ a.ci.best) (a.ci.deep e e1)
    · rw [if_pos (t := []) (e := [HushGames.Game.told])]; split <;> split <;> simp [gs.1.2 T]
      have ac (y) (t : y ∈ h.accs G w) : y ∈ HushGames.accs G w := by
        unfold HushGames.Host.accs at t; cases r : h.g G <;> rw [r] at t
        exact mem_append_left _ (mem_flatMap.2 ⟨_, mem_range.2 a.j.own.own.1, t⟩); exact mem_append_right _ (mem_flatMap.2 ⟨_, h.e.mem r, t⟩)
      have t1 := T.got hk ch bo ne; have t2 := T.sent hk ch bo fun b t => by obtain ⟨y, t', rfl⟩ := mem_map.1 (ky ▸ t); exact a.wi.hon (ac y t')
      dsimp only at t1 t2; rw [← v1] at t1 t2; rw [ky] at t1 t2; rw [bn] at t1
      simp only [Bool.and_eq_true, all_eq_true, beq_iff_eq, Bool.or_eq_true, any_eq_true, Option.any_eq_true, isPerm_iff]
      refine ⟨fun y u => t1 _ (mem_map_of_mem u), fun x u => .inr ?_⟩; change ∃ y ∈ w.pressed x, _; obtain ⟨_, b1, b2, t2⟩ := t2 x u; obtain ⟨b, b0, rfl⟩ := mem_map.1 b1
      obtain ⟨y, r, sr⟩ := sd.press Λ.A a.wi a.ci (ac b b0) c c1 b2; refine ⟨y, r, ?_⟩; obtain ⟨o, o1, o2⟩ := mem_filterMap.1 r
      rw [Option.ite_none_right_eq_some] at o2; simp only [Option.map_eq_some_iff, Bool.and_eq_true, beq_iff_eq, HushGames.Rec.yes, Option.any_eq_true, Option.isSome_iff_exists] at o2
      clear r; obtain ⟨⟨⟨⟨_, o2, _, rfl⟩, _, o3⟩, rfl⟩, _, o4, rfl⟩ := o2; obtain ⟨_, s, -, p2, p3, p4⟩ := a.wi.pay Λ.A o1 o2; unfold HushGames.Rec.pay at o3; rw [p2] at o3; cases s <;> cases o3
      obtain ⟨rfl, _, p5, p6⟩ := p4 _ _ rfl; cases o4.symm.trans p5
      simp only [HushGames.Pay.fits, Bool.and_eq_true, isPerm_iff, beq_iff_eq] at p6; obtain ⟨l, l1, l2⟩ := t2 _ _ _ _ p3 rfl (p6.1.1.1.1.1.trans sr); exact ⟨l, l1, l2.trans (p6.1.1.1.1.2.filter _)⟩
  | _ => exact absurd nofun n'
def plugS : Plug S U G where
  Gl w := GS S U G w ∧ HushGames.Sgd U G w; F := FL S U; R w e _ := KL S U G w e []; K w e _ l := KL S U G w e l
  nil := ⟨⟨⟨nofun, fun _ => nofun⟩, nofun⟩, fun _ _ m => nomatch mem_singleton.1 m⟩
  fle a h := h.le a; rle a _ _ h := h.le a
  eqv a := ⟨.imp (GS.qt ⟨a.same.2.2.2.2.2.1, fun g m u => (a.alarm g m).resolve_right (by rintro rfl; simp at u)⟩ a.le.chains.subset) (.le a.le a.same.2.1), KL.le a.le⟩
  soft a _ _ := .imp (GS.qt ⟨a.same.2.2.2.2, fun g m u => (a.alarm g m).resolve_right (by rintro rfl; simp at u)⟩ a.le.chains.subset) (.le a.le a.same.1)
  answer _ _ _ _ := .imp (GS.qt ⟨HushGames.answer_eq.1.2.2.2.2.2.1, fun g m u => (HushGames.answer_eq.2.2.1 g m).resolve_right (by rintro (rfl | rfl | rfl) <;> simp at u)⟩ HushGames.answer_le.chains.subset) (.le HushGames.answer_le HushGames.answer_eq.1.2.1)
  mine := fun {w c b _} p n _ u d _ _ _ _ ⟨g, sd⟩ => ⟨g.qt ⟨HushGames.mine_e.1.2.2.2.2.2.1, fun x m t => by
    simp only [HushGames.mine, HushGames.ring_def] at m; rw [if_pos] at m; (split at m <;> split at m <;> rcases t with rfl | rfl <;> simpa using m)
    refine all_eq_true.2 fun y s => ?_; simp only [Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not]; intro o; obtain ⟨e, e1, e2⟩ := g.2 y o
    exact e2 _ u ((d e e1).trans (suffix_cons ..)) (by split at s; exact s; simp only [mined, flatMap_cons, flatMap_nil, append_nil] at s ⊢; exact mem_append_left _ s)⟩ p.le.chains.subset, fun x y m => by
      rw [HushGames.mine_e.1.2.1] at m; obtain ⟨t, s, a, b, e⟩ := (mem_append.1 m).elim (sd x y) fun m => by cases mem_singleton.1 m; exact n
      exact ⟨t, s, a, b, p.le.sig e⟩⟩
  disk _ := KL.disk
  boot wi j _ n _ _ a _ f _ h x y := KL.boot Λ wi j n a f (h.imp (·.1) fun ⟨s, V, a, b, c, d⟩ => by simp only [Prod.mk.injEq] at d; exact ⟨s, V, a, b, c, d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩) x y _
  step _ _ _ _ := KL.step Λ Sg
  emit a l f c g k := ⟨⟨g.1.emit Λ Sg a f k g.2, g.2.le (HushGames.emit_fm ..).le (HushGames.emit_fm ..).same.2.1⟩, k.emit Λ a l f c⟩
  done := id
theorem «show» (f : G.wf = true) (p : Play U G w) : .show ∉ w.alarm := ((plugS Λ Sg).play Λ f p).1.1.1
theorem told (T : LawT S U G) (f : G.wf = true) (p : Play U G w) : .told ∉ w.alarm := ((plugS Λ Sg).play Λ f p).1.1.2 T
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.show
#print axioms LedgerRules.ConsentProgram.told
