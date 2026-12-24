import WalletProgram.KeysGame
import WalletProgram.OutputNotes
/-! What a line knows: each request is a kept file, or shut fin deep. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI credit Book Pre emit)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
/-- keys that honest cards gave -/
def Crd (k : E.K) : Prop := (∃ g R d p q s y, (L.fn g).fit R d = true ∧ k = (L.fn g).keysR R ∧ Drew U G p q s (.card d, y)) ∨ ∃ g l p, (L.fn g).keys1 l = some k ∧ ∀ d ∈ l, ∃ q s y, Drew U G p q s (.card d, y)
structure LawS : Prop where
  pos : N.accts ≠ 0
  ksi : ∀ {g g' k k'}, U.host g k → U.host g' k' → Crd U G k → Crd U G k' → S.ks k = S.ks k' → L.kid k = L.kid k'
/-- texts and Sent records -/
structure LawT : Prop where
  got : ∀ {g k c}, U.host g k → U.ch c → Born S g k c → c ≠ [] → let v := viewOf (S := (L.env g).sys) k (keptOf L S g k c)
    ∀ y ∈ S.ks k, ∀ e ∈ credit y g.born c, (L.lines k (v.held.map (·.x)) v.chain).lookup e.1.id = some [e.1.to]
  sent : ∀ {g k c}, U.host g k → U.ch c → Born S g k c → (∀ a ∈ S.ks k, HushGames.Hon U G a) → let v := viewOf (S := (L.env g).sys) k (keptOf L S g k c)
    ∀ x ∈ L.sent k v.chain, ∃ a ∈ S.ks k, x ∈ HushGames.spentBy a 0 c ∧ ∀ p q z y, Drew U G p q (.pay z 0) y → L.prog.about q = x → z.src = N.avk a →
      ∃ l ∈ (L.lines k (v.held.map (·.x)) v.chain).lookup x, (l.filter (·.2.1 != 0)).Perm (z.to.filter (·.2.1 != 0))
abbrev Fi (E : Env) := E.I × E.I × E.P
def Shut (x : N.I) (b : Chain N) : Prop := ∀ d, U.ch d → b <:+ d → x ∈ mined d → x ∈ mined b
def Vd (gb : Gp N × Nat) (k : E.K) (x : N.I) (b : Chain N) : Prop := ∃ g, ∃ q : E.Q, U.host g k ∧ (g.grp, g.born) = gb ∧ U.plan k q.plan ∧ L.up (E.txid q.plan) = x ∧ (viewOf (S := (L.env g).sys) k (keptOf L S g k b)).void q = true
def Fnd (k : E.K) (p : E.P) : Prop := ∃ g c, U.ch c ∧ ∀ i ∈ E.ins p, ∃ z ∈ chOf L S g c, ∃ n ∈ E.scan k z.2, E.nid n = i
def Asked (w : World L.prog) (k : E.K) (p : Fi E) : Prop := U.plan k p.2.2 ∧ w.asked (L.unaid p.2.1) (L.up (E.txid p.2.2)) = true
def Kn (w : World L.prog) (gb : Gp N × Nat) (k : E.K) (l : List (Nat × N.I)) (pl : List (Fi E)) (mx : Nat) : Prop := ∀ y ∈ l, w.asked y.1 y.2 = true ∧ ((∃ p ∈ pl, L.unaid p.2.1 = y.1 ∧ L.up (E.txid p.2.2) = y.2) ∨
  ∃ c ∈ w.chains, c.length ≤ mx ∧ Vd S U gb k y.2 (c.drop N.fin) ∧ (y.2 ∈ mined (c.drop N.fin) → ∀ p ∈ pl, L.unaid p.2.1 ≠ y.1))
def FL (w : World L.prog) (f : L.File) : Prop := ∀ q ∈ f.2.2.2.1, Fnd S U f.2.1 q.plan ∧ Asked U w f.2.1 q.id
/-- the disk that will boot is the line's own -/
def Mine (w : World L.prog) (e : HE L.prog) (g : Cfg N) (f : L.File) : Prop := f.1 = (g.grp, g.born) ∧ (∃ u, Le u w ∧ (WInv U G u ∧ Crd U G f.2.1) ∧ S.ks f.2.1 = (e.accs G u).map (·.1) ∧ ∀ x ∈ e.g G, (x.key u).isSome = true) ∧ (E.stream = false → f.2.2.2.2 = 0)
structure KK (w : World L.prog) (e : HE L.prog) {g} (h : Host L g) (A : E.K → Fi E → Prop) : Prop where
  fs : ∀ f ∈ h.fs, FL S U w f
  pl : ∀ k ∈ h.s.sig.kv, (∀ p ∈ h.s.sig.pl, Fnd S U k.1 p.2.2 ∧ A k.1 p) ∧ Kn S U w (g.grp, g.born) k.1 e.know h.s.sig.pl h.s.sig.mx
  old : h.s.sig.kv = none → e.know = [] ∨ ∃ f, h.fs = [f] ∧ Mine S U G w e g f ∧ Kn S U w f.1 f.2.1 e.know (f.2.2.2.1.map (·.id)) (max f.2.2.2.2 f.2.2.1.ids.size)
def isShow : GOut L → Prop | .show .. => True | _ => False
/-- the first request of a new file is still to be read -/
def Pend (e : HE L.prog) (l : List (GOut L)) (k : E.K) (p : Fi E) : Prop := U.plan k p.2.2 ∧ (∃ a ∈ e.armed, a.1 = L.unaid p.2.1) ∧ (∀ y ∈ l, ¬isShow y) ∧ ∃ m x, .ask m (L.unaid p.2.1) (e.st.1.grp, .press p.1 x) ∈ l
/-- K of the plug; R = KL .. [] -/
def KL (w : World L.prog) (e : HE L.prog) (l : List (GOut L)) : Prop := (e.shown = none → e.armed = []) ∧ KK S U G w e e.st.2 fun k p => Asked U w k p ∨ Pend U e l k p
variable {S U G} (Λ : Laws L S U G) (Sg : LawS S U G) {g : Cfg N} {w v : World L.prog} {e e' : HE L.prog} {h0 b b' : Host L g} {V V' : List E.I} {x co i hs sg c A A'}
theorem Asked.le (a : Le w v) {k p} (h : Asked U w k p) : Asked U v k p := ⟨h.1, a.asked h.2⟩
theorem FL.le (a : Le w v) {f} (h : FL S U w f) : FL S U v f := fun q m => (h q m).imp_right (.le a)
theorem Kn.le (a : Le w v) {gb k l l' pl mx} (s : l' ⊆ l) (h : Kn S U w gb k l pl mx) : Kn S U v gb k l' pl mx := fun y m => (h y (s m)).imp a.asked (.imp_right fun ⟨c, u, r⟩ => ⟨c, a.chains.subset u, r⟩)
theorem KK.to (h : KK S U G w e b A) (a : Le w v) (o : e'.own = e.own ∧ e'.grp = e.grp) (f : b'.fs = b.fs ∧ b'.s.sig = b.s.sig) (p : ∀ k ∈ b.s.sig.kv, ∀ y ∈ b.s.sig.pl, A k.1 y → A' k.1 y)
    (n : ∀ y ∈ e'.know, y ∈ e.know ∨ b.s.sig.kv ≠ none ∧ v.asked y.1 y.2 = true ∧ ∃ p ∈ b.s.sig.pl, L.unaid p.2.1 = y.1 ∧ L.up (E.txid p.2.2) = y.2) : KK S U G v e' b' A' := by
  refine ⟨f.1 ▸ fun y m => (h.fs y m).le a, f.2 ▸ fun k m => ⟨fun y u => ((h.pl k m).1 y u).imp_right (p k m y u), fun y u => (n y u).elim ((h.pl k m).2.le a (fun _ => id) y) fun z => ⟨z.2.1, .inl z.2.2⟩⟩, f.2 ▸ f.1 ▸ fun z => ?_⟩
  have s : e'.know ⊆ e.know := fun y u => (n y u).resolve_right (·.1 z)
  refine (h.old z).imp (fun t => subset_nil.1 (by rwa [t] at s)) fun ⟨y, p, ⟨q, ⟨u, r1, r2, r⟩, t⟩, k⟩ => ⟨y, p, ⟨q, ⟨u, r1.trans a, r2, ?_⟩, t⟩, k.le a s⟩
  unfold HE.accs HE.g at r ⊢; rw [o.1, o.2]; exact r
theorem KL.le (a : Le w v) {l} (h : KL S U G w e l) : KL S U G v e l := ⟨h.1, h.2.to a ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ _ _ => .imp_left (.le a)) fun _ => .inl⟩
theorem KL.asked (h : KL S U G w e []) : KK S U G w e e.st.2 (Asked U w) := h.2.to (.refl w) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ _ _ y => y.resolve_right fun ⟨_, _, _, _, _, z⟩ => nomatch z) fun _ => .inl
theorem KL.disk (h : KL S U G w e []) : ∀ f ∈ (L.prog.disk e.st).1, FL S U w f := fun f u => by
  have m := h.asked; generalize e.st = s at m u; obtain ⟨g, h⟩ := s; simp only [Link.prog, State.disk] at u m; cases c : h.s.core <;> rw [c] at u; exact m.fs f u
  cases mem_singleton.1 u; exact fun q t => (m.pl _ (kv_mem c)).1 _ (mem_map_of_mem t)
theorem chOf_drop : ∀ n c, (chOf L S g c).drop n = chOf L S g (c.drop n) | 0, _ => rfl | _ + 1, [] => rfl | n + 1, _ :: c => chOf_drop n c
theorem thin_drop {Y : Sys} {k th} : ∀ n (c : Ch Y), (thinCh k th c).drop n = thinCh k th (c.drop n) | 0, _ => rfl | _ + 1, [] => rfl | n + 1, _ :: c => thin_drop n c
theorem thin_mem {Y : Sys} {k th} : ∀ {c : Ch Y} {z}, z ∈ thinCh k th c → ∃ y ∈ c, ∃ l, z.2 = th l y.2
  | _ :: _, _, m => (mem_cons.1 m).elim (fun e => ⟨_, mem_cons_self, _, congrArg (·.2) e⟩) fun m => let ⟨y, a, b⟩ := thin_mem m; ⟨y, mem_cons_of_mem _ a, b⟩
theorem kept_drop {k} (n c) : (keptOf L S g k c).drop n = keptOf L S g k (c.drop n) := by unfold keptOf; split; exact (thin_drop (Y := (L.env g).sys) n _).trans (congrArg _ (chOf_drop n c)); exact chOf_drop n c
theorem Al.chain (a : Al h0 now b x i hs sg) (h : i.chain = true) : ∀ j y ag hd, x ≠ .act j y ag hd := by
  rintro _ _ _ _ rfl; cases i <;> cases h <;> cases a <;> simp_all
theorem M.blt (m : M S U G w e b V) {k p} (u : k ∈ b.s.sig.kv) (t : p ∈ b.s.sig.pl) : Blt S U w k.1 p := by obtain ⟨q, t', rfl⟩ := mem_map.1 t; exact ((m.inv.pend q t').2 k u).1
theorem M.crd (i : WInv U G w) (o : Own G w e g) (a : M S U G w e b V) {k} (m : k ∈ b.s.sig.kv) : Crd U G k.1 := by
  have en := a.inv.sig.en; have c := o.cfg; have mk := Option.mem_map_of_mem (·.1) m; unfold HE.cfg at c
  cases x : e.g G with
  | none => rw [x] at c; subst c; obtain ⟨l, p, -, q⟩ := en.one rfl _ mk; exact .inr ⟨_, l, e.own, p, fun d y => let ⟨q, s, z, t⟩ := q d y e.own (by simp [HE.who, x]); ⟨q, s, z, (i.ap t).1⟩⟩
  | some y =>
    rw [x] at c; have f := i.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have f := f.2 y (e.mem x)
    have n : (L.env g).n = y.mem.length := by rw [c]; rfl
    obtain ⟨r, p, q, t⟩ := en.keys (by omega) _ mk; have t' : (L.env g).t r = y.t := by subst c; rfl
    refine Classical.byContradiction fun z => ?_
    have := HushGames.nodup_le (b := (y.mem.zipIdx.filter (·.1 == none)).map (toString ·.2)) en.nd fun s u => by
      obtain ⟨_, v, j, b1, d, rfl, b2, b3⟩ := en.seen s u; cases (en.ros r p).symm.trans v; refine mem_map.2 ⟨(none, j), mem_filter.2 ⟨mem_zipIdx_iff_getElem?.2 ?_, rfl⟩, rfl⟩
      have l : j < y.mem.length := n ▸ b1; cases v : y.mem[j]; simp [l, v]
      obtain ⟨_, _, _, b4⟩ := b3 _ (by simp [HE.who, x, l, v]; rfl); exact absurd (.inl ⟨g, r, d, _, _, _, _, b2, q, (i.ap b4).1⟩) z
    have b : y.bad = countP (·.1 == none) y.mem.zipIdx := by have := countP_map (p := (· == none)) (f := Prod.fst) (l := y.mem.zipIdx); rw [zipIdx_map_fst] at this; exact this
    rw [length_map, ← countP_eq_length_filter] at this; omega
include Λ
theorem Vd.shut {gb k x c} : Vd S U gb k x c → Shut U x c := fun ⟨_, _, a, _, b, e, v⟩ _ n ⟨_, t⟩ => by subst t e; exact Λ.P.void a b n v
theorem Blt.act (ua : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a) {k p} (h : Blt S U w k p) : L.aid (L.unaid p.2.1) = p.2.1 ∧ ∃ y a b c, w.acts[L.unaid p.2.1]? = some (.pay y a b c) := by
  obtain ⟨i, _, _, _, _, _, _, _, _, _, _, _, a, -, -, d, -⟩ := h; rw [d, Λ.C.aid (ua i _ a)]; exact ⟨rfl, _, _, _, _, a⟩
theorem M.grp (wi : WInv U G w) (o : Own G w e g) (m : M S U G w e b V) {k} (u : k ∈ b.s.sig.kv) : ∀ x ∈ e.g G, (x.key w).isSome = true := fun y t => by
  have f := wi.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have f := f.2 y (e.mem t)
  have n : (L.env g).n = y.mem.length := by rw [o.cfg, HE.cfg, Option.mem_def.1 t]; rfl
  obtain ⟨r, p, -⟩ := m.inv.sig.en.keys (by omega) _ (Option.mem_map_of_mem (·.1) u); rw [(m.keys Λ wi o u).2 y t r p]; rfl
/-- a new file: of the act in hand, on notes found, at the top -/
theorem Mic.new (cx : Cx U G w e h0 x co) (m : M S U G w e b V) (a : Al h0 (1000 * w.now) b x i hs sg) (μ : Mic S U G w e b V c i b' V') (kv : (∃ j y ag hd, x = .act j y ag hd) → b.s.sig.kv = h0.s.sig.kv)
    {y l z q k} (u : .planned y l z q ∈ (step c b.s i).2) (t : k ∈ b.s.sig.kv) : Fnd S U k.1 q.plan ∧ k.2.1.ids.size = b.s.sig.mx ∧ ∃ j p a b c d f, x = .act j (.pay p a b c) d f ∧ L.unaid q.aid = j := by
  obtain ⟨-, sy, -, k0, op, pl⟩ := (μ.st.outs _ u).resolve_left id; cases op.2.1.symm.trans (μ.kv.trans t); obtain ⟨M, tk, bd, ai, un, -⟩ := plan_spec (TU_truth Λ) op.1 pl
  obtain ⟨j, _, _, _, _, _, _, rfl⟩ := μ.plan a u; have wa := cx.act rfl; have hk := (m.key _ t).1
  refine ⟨?_, (m.top _ t).2.2 ((congrArg Sig.synced μ.wk.1).symm.trans op.2.2.2.1) (op.view (TU_truth Λ)).choose_spec.2.2.1, j, _, _, _, _, _, _, rfl, ?_⟩
  · obtain ⟨M0, tk', rfl⟩ := Option.map_eq_some_iff.1 tk; obtain ⟨d, ch, -, rfl⟩ := TU_inv tk'; refine ⟨g, d, ch, fun n s => ?_⟩
    obtain ⟨o, s', rfl⟩ := mem_map.1 ((Λ.P.ins bd).1.subset s); obtain ⟨r, e1, ⟨y, e2, e3⟩, -⟩ := (un o s').1; unfold kept at e2; split at e2; rotate_left; exact ⟨y, e2, r, e3, e1⟩
    obtain ⟨y', e4, _, e5⟩ := thin_mem e2; rw [e5, (Λ.C.thin ‹_› hk ch).1.scan] at e3; exact ⟨y', e4, r, e3, e1⟩
  suffices q.aid = L.aid j by rw [this, Λ.C.aid (cx.ua j _ wa)]
  have old (z) (s : z ∈ (LedgerRules.ConsentProgram.wk c b.s).pend) : z.id ∈ b.s.sig.pl := wk_pl.1 ▸ mem_map_of_mem s
  cases a with
  | word ck ac s =>
    have e0 := (Prod.mk.inj (Option.some.inj ((kv_mem ck).symm.trans ((kv ⟨_, _, _, _, rfl⟩).symm.trans t)))).1; rw [e0] at ac; have i0 := Is.act ac
    rcases s with rfl | ⟨q', s1, s2, rfl⟩ <;> rcases sy with ⟨y0, ⟨⟩, sy⟩ | ⟨z, s, e1, -, r⟩ <;> try cases e1
    · rcases sy with rfl | ⟨z, s, r, rfl⟩; exact ai.trans (Λ.P.aid i0).1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o1, o2, o3, o4, -⟩ := m.blt t (old z s); cases aid_inj Λ cx o1 wa (o4.symm.trans (r.trans (Λ.P.aid i0).1)); cases o1.symm.trans wa
      exact ai.trans (Λ.P.aid (.same o2 i0 o3)).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o1, o2, o3, o4, -⟩ := m.blt t (old z s); have := m.inv.sig.fn _ (old z s) _ (mem_map_of_mem s1) (by injection e1 with e1; injection e1 with _ e1; exact e1.symm)
      exact ai.trans ((Λ.P.aid (.redo o2 o3 r)).1.trans (o4.symm.trans ((congrArg (·.2.1) this).trans s2)))
  | _ => rcases sy with ⟨_, s, -⟩ | ⟨_, -, s, -⟩ <;> simp_all
omit Λ in
def IsNew (x : GIn L) (b : Host L g) (p : Fi E) : Prop := (∃ y a b c d f, x = .act (L.unaid p.2.1) (.pay y a b c) d f) ∧ ∃ m y, .ask m (L.unaid p.2.1) (g.grp, .press p.1 y) ∈ b.out
include Sg
theorem KK.mic (cx : Cx U G w e h0 x co) (pre : ∀ j y ag hd, x = .act j y ag hd → ∀ k ∈ h0.s.sig.kv, ∀ d ∈ w.chains, HushGames.tipOf d = L.up k.2.1.tip → ∀ t ∈ mined d, w.asked j t = false)
    (m : M S U G w e b V) (m' : M S U G w e b' V') (a : Al h0 (1000 * w.now) b x i hs sg) (μ : Mic S U G w e b V c i b' V') (kv : (∃ j y ag hd, x = .act j y ag hd) → b.s.sig.kv = h0.s.sig.kv)
    (h : KK S U G w e b fun k p => Asked U w k p ∨ IsNew x b p) : KK S U G w e b' fun k p => Asked U w k p ∨ IsNew x b' p := by
  obtain ⟨-, sm, l, eo, -, pr⟩ := μ.em; have fs : b'.fs = b.fs := sm.rest.1
  cases z : b.s.sig.kv with
  | none =>
    refine ⟨fs ▸ h.fs, fun k u => ?_, fun _ => fs ▸ h.old z⟩; have ky := (m'.keys Λ cx.wi cx.own u).1; have cr := m'.crd cx.wi cx.own u; have sg := μ.sig; rw [sg] at u ⊢; obtain ⟨k0, t, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨p, q, r, -, hk⟩ := μ.st.boot (kv_none.1 (μ.kv.trans z)) k0 t; rw [show (wk c b.s).load = _ from (congrArg Sig.load μ.wk.1).trans (m.nil (kv_none.1 z)).2.2] at p q r
    have pl : (step c b.s i).1.sig.pl = (((L.load g b.fs k0.k).map (·.2.1)).getD []).map (·.id) := by simp only [State.sig, q, shut_id]
    rw [pl]; cases y : L.load g b.fs k0.k with
    | none =>
      refine ⟨nofun, (h.old z).elim (fun t => t ▸ nofun) fun ⟨f, f1, ⟨_, ⟨u, u1, u2, u3, u4⟩, _⟩, _⟩ => ?_⟩; obtain ⟨_, f2⟩ := (m.fs f (f1 ▸ mem_cons_self)).host
      suffices e.accs G u = e.accs G w by simp [Link.load, f1, Sg.ksi f2 hk u2.2 cr (u3.trans (this ▸ ky.symm))] at y
      unfold HE.accs; cases o : e.g G; rfl; obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 (u4 _ o); simp only [Option.elim, HushGames.shared, s, HushGames.key_mono Λ.A u2.1 cx.wi u1.ap (e.mem o) s]
    | some d =>
      obtain ⟨-, f, f1, f2, f3, f4⟩ := load_ok Λ m.fs (cx.ci.sfx _ cx.ci.best [] nil_suffix) hk d y; rw [y] at p r; simp only [Option.map_some, Option.getD_some, f3] at r ⊢
      refine ⟨fun s u => by obtain ⟨s, u', rfl⟩ := mem_map.1 u; exact f2 ▸ (h.fs f f1 s u').imp_right .inl, (h.old z).elim (fun t => t ▸ nofun) fun ⟨f', g1, ⟨g2, _, g3⟩, g4⟩ => ?_⟩
      cases mem_singleton.1 (g1 ▸ f1); have sz : k0.v.ids.size = f.2.2.1.ids.size := by
        have := f4 g2; obtain ⟨_, _, _, _⟩ := f; cases g2; rw [p]; exact congrArg (·.ids.size) (eq_of_heq this)
      suffices (step c b.s i).1.sig.mx = _ by rw [this, ← g2, ← f2]; exact g4
      simp only [Sig.mx, State.sig, t, r, Option.map_some, Option.getD_some, sz]; cases s : E.stream <;> simp [g3, s]; omega
  | some k0 =>
    have nn : (wk c b.s).core ≠ none := fun t => nomatch (μ.kv.symm.trans (kv_none.2 t)).symm.trans z
    obtain ⟨k, u, p, mv⟩ := μ.key a.no.1 k0 z; obtain ⟨h1, h2⟩ := h.pl k0 z
    have mx : b.s.sig.mx ≤ b'.s.sig.mx := mv.elim (fun ⟨r, q, _⟩ => by subst r; simp only [Sig.mx, q, z, Option.mem_def.1 u]; exact Nat.le_refl _) fun t => (t.2.2 (m.top _ z).1 (m.top _ z).2.1).2.2.1
    have nw (s) (t : s ∈ b'.s.sig.pl) := (μ.st.news nn s (μ.sig ▸ t)).imp_left (wk_pl.1 ▸ ·)
    refine ⟨fs ▸ h.fs, fun _ t => ?_, fun t => nomatch t.symm.trans u⟩; cases u.symm.trans t; rw [p]
    refine ⟨fun s t => (nw s t).elim (fun t => (h1 s t).imp_right (.imp_right (.imp_right fun ⟨n, y, o⟩ => ⟨n, y, eo ▸ mem_append_left _ o⟩))) fun ⟨_, _, q, t1, t2, n, y, _, t3⟩ => ?_, fun y t => (h2 y t).imp_right ?_⟩
    · subst t2; obtain ⟨r1, -, _, _, _, _, _, _, _, r2, rfl⟩ := μ.new Λ cx m a kv t1 z; exact ⟨r1, .inr ⟨⟨_, _, _, _, _, _, r2⟩, n, y, eo ▸ mem_append_right _ (pr _ _ _ q.id (μ.sig ▸ t) t3)⟩⟩
    rintro (⟨s, s1, s2, s3⟩ | ⟨d, d1, d2, d3, d4⟩)
    · obtain ⟨q, q1, rfl⟩ := mem_map.1 (wk_pl (c := c).1 ▸ s1); refine (μ.st.keeps nn q q1).imp (fun o => ⟨_, μ.sig ▸ o, s2, s3⟩) fun ⟨ch, k', o1, o2, o3⟩ => ?_
      rw [← μ.sig] at o1 o3; cases u.symm.trans o1; obtain ⟨hk, ⟨d, d1, d2, -⟩, -⟩ := m'.key k u; obtain ⟨v1, v2, v3⟩ := m'.view Λ cx.wi u d1 d2
      refine ⟨d, d1, v2 ▸ mx_ge u, ?_, fun _ s o f => o3 s o ?_⟩
      · refine ⟨g, q, p ▸ hk, rfl, ((h1 _ s1).2.resolve_right fun o => let ⟨_, _, _, _, _, _, o⟩ := o.1; a.chain ch _ _ _ _ o).1, s3, p ▸ ?_⟩
        have l : (keptOf L S g k.1 d).length = d.length := by rw [← v3, v1, viewOf_eq]; simp
        rw [View.keep, v3, v1, cut_view, l, kept_drop] at o2; rw [← Λ.C.fin, show d.drop E.fin = d.drop (d.length - (d.length - E.fin)) from by
          by_cases o : E.fin ≤ d.length; rw [Nat.sub_sub_self o]; rw [drop_of_length_le (by omega), drop_of_length_le (by omega)]]; simpa using o2
      · rw [← ((m'.blt u o).act Λ cx.ua).1, f, ← s2, ((m.blt z s1).act Λ cx.ua).1]
    · refine .inr ⟨d, d1, Nat.le_trans d2 mx, d3, fun o s r => (nw s r).elim (d4 o s) fun ⟨_, _, q, t1, t2, _⟩ f => ?_⟩
      subst t2; obtain ⟨-, r1, _, _, _, _, _, _, _, r2, r3⟩ := μ.new Λ cx m a kv t1 z; obtain ⟨-, ⟨n, n1, n2, -⟩, -⟩ := m.key _ z
      have := pre _ _ _ _ r2 k0 (kv ⟨_, _, _, _, r2⟩ ▸ z) n n1 n2 _ (HushGames.mined_sfx (cx.ci.under d1 n1 ((m.view Λ cx.wi z n1 n2).2.1 ▸ r1 ▸ d2)) o)
      rw [← r3, show L.unaid q.aid = y.1 from f, (h2 y t).1] at this; cases this
end LedgerRules.ConsentProgram
