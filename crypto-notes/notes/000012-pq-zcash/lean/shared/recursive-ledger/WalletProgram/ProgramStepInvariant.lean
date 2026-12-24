import WalletProgram.GameBase
/-! One program step inside the world keeps the host's invariant; what its outputs say. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) {g : Cfg N}
/-- the setting of one step of the world: e holds the game's notes after the input is booked -/
structure Cx (w : World L.prog) (e : HE L.prog) (h0 : Host L g) (x : GIn L) (co : E.I) : Prop where
  (wi : WInv U G w) (ci : CI w) (ua : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a) (own : Own G w e g) (last : e.last = w.now) (out : h0.out = [])
  u0 : ∃ h : Host L g, U.st ⟨g, h⟩ ∧ h.s = h0.s ∧ h.e = h0.e
  u1 : U.st ⟨g, h0.step (1000 * w.now) co x⟩
  net : ∀ {s hs pf m}, x = .net s hs pf m → U.msg m ∧ hs ⊆ e.heard
  act : ∀ {i a ag hd}, x = .act i a ag hd → w.acts[i]? = some a
  rep : ∀ {m q y}, x = .rep m q (some y) → (∀ p ∈ e.who G m, ∃ s, Ap w p q s y) ∧ sigOk G w y.2 = true
  stale : x = .stale → e.ok = some w.now
  co : U.word (L.up co)
structure Mic (w : World L.prog) (e : HE L.prog) (b : Host L g) (V : List E.I) (c : Ctx (L.env g)) (i : In (L.env g)) (b' : Host L g) (V' : List E.I) : Prop where
  now : c.now = 1000 * w.now
  st : Step (TU S U g) (XO S U G w e g) c (wk c b.s) (if slept c b.s then [] else V) i (step c b.s i) V'
  em : Emits (TU S U g) (XO S U G w e g) { b with s := (step c b.s i).1 } V' (step c b.s i).2 b'
  eq : ∃ n co a, b' = (step c b.s i).2.foldl (Host.emit · n co a) { b with s := (step c b.s i).1 }
  wk : (wk c b.s).sig = { b.s.sig with ok := (wk c b.s).ok } ∧ ((wk c b.s).ok = b.s.ok ∨ (wk c b.s).ok = 0 ∧ b.s.seen ≠ c.now) ∧ (wk c b.s).found = b.s.found
variable {S U G} (Λ : Laws L S U G) {w : World L.prog} {e : HE L.prog} {h0 b b' : Host L g} {V V' : List E.I} {x co i hs sg c}
theorem wk_sig {c : Ctx E} {s : State E} (h : s.seen ≤ c.now) : (wk c s).sig = { s.sig with ok := (wk c s).ok } ∧ ((wk c s).ok = s.ok ∨ (wk c s).ok = 0 ∧ s.seen ≠ c.now) ∧ (wk c s).found = s.found := by
  unfold wk; split; rotate_left; exact ⟨rfl, .inl rfl, rfl⟩
  rename_i z; refine ⟨?_, .inr ⟨rfl, by unfold slept at z; omega⟩, rfl⟩; simp only [State.sig, shut_id, shut_st, if_neg (Nat.not_lt.2 h), Option.map_map]; rfl
theorem step_core {c : Ctx E} {s : State E} {i} : (step c s i).1.core = (act c (wk c s) i).1.core := by
  show ((act c (wk c s) i).then _).1.core = _; unfold R.then; dsimp only; split <;> rfl
theorem kv_none {s : State E} : s.sig.kv = none ↔ s.core = none := by simp [State.sig]
theorem kv_mem {s : State E} {k} (h : s.core = some k) : (k.k, k.v, k.time, k.got) ∈ s.sig.kv := Option.mem_map_of_mem _ h
theorem Al.no (a : Al h0 now b x i hs sg) : i ≠ .user .rescan ∧ i ≠ .user .found := by
  cases a with
  | word _ _ u => rcases u with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨nofun, nofun⟩
  | plain _ u => rcases u with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨nofun, nofun⟩
  | _ => exact ⟨nofun, nofun⟩
include Λ
theorem hdr_true (wi : WInv U G w) (o : Own G w e g) {y raw} (m : L.hx y ∈ e.heard) (r : U.raw y raw) : ∃ b c, b :: c ∈ w.chains ∧ N.hdr b ∈ e.heard ∧ L.up (hdOf (E := L.env g) y).id = N.id b ∧ (hdOf (E := L.env g) y).time ≠ 0 ∧
    TU S U g (hdOf (E := L.env g) y).par = some (chOf L S g c) ∧ ∀ k B, U.host g k → (L.fn g).read y raw ((keptOf L S g k c).map (·.2)) = some B → TU S U g (hdOf (E := L.env g) y).id = some ((hdOf (E := L.env g) y, B) :: chOf L S g c) := by
  obtain ⟨b, c, u, z⟩ := o.heard _ m; have v := wi.ch _ u; have d : hdOf (E := L.env g) y = ⟨_, _, _, _⟩ := congrArg (fun x : E.I × E.I × E.I × Nat => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Hd (L.env g).sys)) (Λ.C.hd v r z.symm)
  rw [d]; exact ⟨b, c, u, z ▸ m, Λ.C.ud _, Λ.X.time v, TU_eq Λ v.2 (Λ.C.ud _).symm, fun k B p q => by rw [Λ.C.read p v r z.symm q]; exact TU_eq Λ v (Λ.C.ud _).symm⟩
theorem aid_inj (cx : Cx U G w e h0 x co) {i j a a'} (p : w.acts[i]? = some a) (q : w.acts[j]? = some a') (h : L.aid i = L.aid j) : i = j := by rw [← Λ.C.aid (cx.ua i a p), h, Λ.C.aid (cx.ua j a' q)]
omit Λ in
theorem Al.raw (cx : Cx U G w e h0 x co) (m : M S U G w e b V) (a : Al h0 now b x i hs sg) {y raw} (z : (∃ f bs t, i = .blocks f bs t ∧ (y, raw) ∈ bs) ∨ ∃ f l, i = .feed f y raw l) : hs ⊆ e.heard ∧ U.raw y raw := by
  rcases z with ⟨_, _, _, rfl, z⟩ | ⟨_, _, rfl⟩ <;> cases a
  case blocks => exact ⟨(cx.net rfl).2, .inl ⟨_, _, _, (cx.net rfl).1, z⟩⟩
  case feed => have p := ‹∀ u ∈ _, ∃ _, _›; have q := ‹(_, y, raw, _) ∈ _›; obtain ⟨h, u, -, t⟩ := cx.u0; exact ⟨m.hs, .inr ⟨g, h, u, _, _, _, _, fun y s => let ⟨_, _, r⟩ := p y s; (cx.net r).1, t ▸ q⟩⟩
  all_goals simp_all
theorem mic (cx : Cx U G w e h0 x co) (m : M S U G w e b V) (kk : ∀ k ∈ h0.s.core, ∃ y ∈ b.s.sig.kv, y.1 = k.k) (a : Al h0 (1000 * w.now) b x i hs sg) (pf) :
    ∃ V', Mic S U G w e b V (LedgerRules.ConsentProgram.cx b (1000 * w.now) co (L.ora · hs sg pf)) i (b.run (1000 * w.now) co (L.ora · hs sg pf) i) V' := by
  generalize hc : LedgerRules.ConsentProgram.cx b (1000 * w.now) co (L.ora · hs sg pf) = c; have cn : c.now = 1000 * w.now := hc ▸ rfl; have ca : c.a = L.ora b.e hs sg pf := hc ▸ rfl
  have wks := wk_sig (c := c) (s := b.s) (cn ▸ cx.last ▸ m.seen); have kv : (wk c b.s).sig.kv = b.s.sig.kv := (congrArg Sig.kv wks.1 :); have j := wk_inv (c := c) m.inv
  suffices InOk _ _ c (wk c b.s) _ i by subst hc; obtain ⟨V', p, q⟩ := run_ok (TU_truth Λ) m.inv this; exact ⟨V', rfl, p, q, ⟨_, _, _, rfl⟩, wks⟩
  have hk (k) (u : k ∈ (wk c b.s).core) : U.host g k.k := (m.key _ (kv ▸ kv_mem u)).1
  have wrk {y} (u : (L.env g).work c.a y = true) : L.hx y ∈ hs := by rw [ca] at u; simpa using (Λ.C.work ..).symm.trans u
  cases i
  case blocks =>
    intro st k u y z t M B p q; obtain ⟨r1, r2⟩ := a.raw cx m (.inl ⟨_, _, _, rfl, z⟩); obtain ⟨_, d, -, -, -, -, s1, s2⟩ := hdr_true Λ cx.wi cx.own (r1 (wrk t)) r2
    cases s1.symm.trans p; exact s2 k.k B (hk k u) (by rw [keptOf, if_neg (by simpa using st)]; exact q)
  case feed =>
    intro t k u M B p q; obtain ⟨r1, r2⟩ := a.raw cx m (.inr ⟨_, _, rfl⟩); obtain ⟨_, d, -, -, -, -, s1, s2⟩ := hdr_true Λ cx.wi cx.own (r1 (wrk t)) r2
    rw [Tk, s1] at p; cases p; exact ⟨_, s2 k.k B (hk k u) q⟩
  case card =>
    cases a; rotate_left; simp_all
    subst b hc; refine ⟨fun _ p u => let ⟨s, z⟩ := (cx.rep rfl).1 p u; ⟨_, s, _, z⟩, fun _ k u z => ⟨_, cx.u1, ?_, z⟩⟩
    refine ⟨k, run_misc.2.trans (step_core.trans ?_), rfl⟩; exact u
  case pressed =>
    cases a; rotate_left; rename_i z; simp only [reduceCtorEq, exists_false, false_or, or_false, In.pressed.injEq] at z; obtain ⟨_, _, -, -, rfl⟩ := z; exact fun _ _ _ _ => nofun
    subst b; intro k u q _ y hy d rd _ md ac gd nw f; cases hy; obtain ⟨h, t, hs, -⟩ := cx.u0; obtain ⟨k0, z1, z2⟩ := Option.map_eq_some_iff.1 (kv ▸ kv_mem u)
    exact ⟨f.1, nodup_cons.2 ⟨nw, f.2.1⟩, fun s v => (mem_cons.1 v).elim (fun v => v ▸ ⟨_, _, pf, rd, d, g, _, h, (cx.rep rfl).2, ca ▸ gd, rfl, t, ⟨k0, hs ▸ z1, congrArg (·.1) z2⟩, hs ▸ ((show (wk c h0.s).cards = h0.s.cards from (congrArg Sig.cards wks.1 :)) ▸ md), ac⟩) (f.2.2 s)⟩
  case user u =>
    intro k y ins q sy op pl; obtain ⟨M, tm, bd, ai, un, -⟩ := plan_spec (TU_truth Λ) op.1 pl; obtain ⟨_, tm', rfl⟩ := Option.map_eq_some_iff.1 tm; obtain ⟨d, ud, -, rfl⟩ := TU_inv tm'
    replace un := fun n v => (un n v).1; refine ⟨?_, .nil, nofun⟩
    have old (z) (t : z ∈ (wk c b.s).pend) : Blt S U w k.k z.id := ((j.pend z t).2 _ op.2.1).1
    rcases sy with ⟨y0, ⟨⟩, sy⟩ | ⟨z, t, ⟨⟩, -, r⟩
    · cases a; rotate_left; simp_all
      rename_i k0 _ ck ac _ t; obtain ⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ := t; obtain ⟨_, s1, s2⟩ := kk _ ck; cases op.2.1.symm.trans (kv ▸ s1); have s2 : k.k = k0.k := s2
      have i0 := Is.act (s2 ▸ ac); have wa := cx.act rfl
      rcases sy with rfl | ⟨z, t, r, rfl⟩; exact ⟨_, _, _, _, _, _, g, _, _, _, _, _, wa, i0, bd, ai.trans (Λ.P.aid i0).1, d, ud, un⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o1, o2, o3, o4, -⟩ := old z t; cases aid_inj Λ cx o1 wa (o4.symm.trans (r.trans (Λ.P.aid i0).1)); cases o1.symm.trans wa
      exact ⟨_, _, _, _, _, _, g, _, _, _, _, _, wa, .same o2 i0 o3, bd, ai.trans (Λ.P.aid (.same o2 i0 o3)).1, d, ud, un⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o1, o2, o3, -⟩ := old z t; exact ⟨_, _, _, _, _, _, g, _, _, _, _, _, o1, .redo o2 o3 r, bd, ai.trans (Λ.P.aid (.redo o2 o3 r)).1, d, ud, un⟩
  all_goals trivial
end LedgerRules.ConsentProgram
