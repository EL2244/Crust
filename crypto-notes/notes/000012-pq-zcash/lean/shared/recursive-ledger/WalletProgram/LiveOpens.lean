import WalletProgram.KeptRequests
import WalletProgram.StreamingSync
import WalletProgram.PaymentDebt
import WalletProgram.ScreenLiveness
import WalletProgram.OnceGame
/-! Opens: a new act of a single account that the largest free notes cover sends its press. -/
namespace LedgerRules.HushGames
variable {N : Net}
/-- afford, cut: no total; notes above dust; inputs and payees 60 at most -/
def Easy (dust : Nat) (k : N.Key) (born : Nat) (c : Chain N) (x : Pay N.I) (lk : List N.I) : Prop :=
  let v := ((credit k born c).filter fun e => e.1.kind == 0 && dust < e.1.to.2.1 && N.ripe e.1 e.2 c.length && !lk.contains e.1.id).mergeSort (·.1.to.2.1 ≥ ·.1.to.2.1)
  c.length + N.life + 8 ≤ x.till ∧ x.total = none ∧ (x.to ≠ [] ∨ x.out ≠ 0) ∧ ∃ j, N.can k c (v.take j) x false = true ∧ j + x.to.length ≤ 60
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram.Op
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Root Easy devB)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) {U : Univ L.prog} (G : HushGames.Env N) (X : LawEg L U)
/-- a single's host on chain c, engine too, is told act i -/
structure Sit {g} (h : Host L g) (k : St (L.env g).sys) (c : Chain N) (co : N.I) (i : Nat) (a : HushGames.Pay N.I) (lg : Bool) (v : Option Nat) : Prop where
  (st : ∃ b : Host L g, U.st ⟨g, b⟩ ∧ b.s = h.s ∧ b.e = h.e) (one : g.grp = none) (core : h.s.core = some k) (host : U.host g k.k) (crd : Crd U G k.k) (ch : U.ch c) (born : Born S g k.k c)
  (view : k.v = viewOf k.k (keptOf L S g k.k c)) (eng : X.At h.e true c) (co : U.word co) (act : U.act i (.pay a false lg v))
abbrev cxt {g} (h : Host L g) (t : Nat) (co : N.I) : Ctx (L.env g) := ⟨t, t, L.dn co, L.ora h.e [] [] []⟩
variable (U) in
def Dv (p : Nat) (q : L.prog.Req) : Prop := ∀ sd ∈ G.seeds[p]?, ∀ co, U.word co → ∃ y s, L.dev sd q co = some y ∧ N.read y.1 = some s
/-- CAN: what the game calls affordable (cut to Easy, Room) the host picks and builds -/
def Can (dust : Nat) (Room : N.Key → Chain N → HushGames.Pay N.I → Bool → Prop) : Prop := ∀ {g h k c co i a lg v y lk} t, Sit (g := g) S G X h k c co i a lg v → y ∈ S.ks k.k → N.avk y = a.src → Easy dust y g.born c a lk → Room y c a lg → ∃ x, L.act k.k i a false lg v.isSome = some x ∧ E.again x = false ∧
    let f := unlocked (E := L.env g) h.s k x; (∀ e ∈ k.v.held, L.up (E.nid e.x) ∉ lk → f e = true) → fileOf (cxt h t co) h.s k x (plain (cxt h t co) k x f) ≠ none
/-- FRESH: the new txid is not mined and names act i; its file name is no other txid's -/
def Fresh : Prop := ∀ {g h k c co i a lg v x l q} t, Sit (g := g) S G X h k c co i a lg v → L.act k.k i a false lg v.isSome = some x → Picked (cxt h t co) h.s k x l → fileOf (cxt h t co) h.s k x l = some q →
    k.v.mined.any (·.1 = E.txid q.plan) = false ∧ (∀ y ∈ h.s.pend, y.rid = q.rid → E.txid y.plan = E.txid q.plan) ∧
    ∀ {k' p j y ln lg v x g a ch ins pl co}, U.act j (.pay y ln lg v) → Is L k' j y ln lg v.isSome x → (L.fn g).build a k' ch x ins pl co = some p → U.plan k' p → E.txid p = E.txid q.plan → j = i
/-- builder and device succeed. Room: the held notes fit history together; a long window fits -/
structure LawB (dust : Nat) (Room : N.Key → Chain N → HushGames.Pay N.I → Bool → Prop) : Prop where
  rd : ∀ a k ch n b, E.ready a k ch n b = true
  can : Can S G X dust Room
  new : ∀ {g h k c co i a lg v x l q} t, Sit (g := g) S G X h k c co i a lg v → L.act k.k i a false lg v.isSome = some x → l ⊆ k.v.held → fileOf (cxt h t co) h.s k x l = some q →
    k.v.mined.any (·.1 = E.txid q.plan) = false → k.v.due q = true ∧ 0 < E.need k.k q.plan ∧ E.acct q.plan < E.accts ∧ E.quorum q.plan = none
  fresh : Fresh S G X
  tag : ∀ {sd q co pg d y}, L.dev sd q co = some (pg, .card d, y) → L.tags q = []
  dev : ∀ {g k p u d r a rd i y ln lg v x g' a' ch ins pl co}, U.act i (.pay y ln lg v) → Is L k i y ln lg v.isSome x → (L.fn g').build a' k ch x ins pl co = some p → g.grp = none → U.plan k p → CardOk L U G g k u d → (L.fn g).cdAcct d = E.acct p → let q := (none, .press r (E.req a k p rd d)); U.rq u q → Dv U G u q ∧ ∀ t ∈ L.tags q, t.2 ∈ L.gave (.card d)
variable (U) in
/-- the device drew pages for each press asked (no groups) -/
def Drawn (w : World L.prog) : Prop := ∀ r ∈ w.recs, r.use = true → ∀ j x, r.q.2 = .press j x → ∃ p, r.who = some p ∧ p < G.seeds.length ∧ r.scr ≠ none ∧ Root G w p r.q ∧ Dv U G p r.q
variable {S G X} {A : Prop} {w z : World L.prog} {h : HushGames.Host L.prog} {V} (Λ : Laws L S U G) (O : LawO L S U G Λ.A) (H : LawSy L S U) {dust Room} (B : LawB S G X dust Room)
/-- the host's files of act i lock nothing -/
def Freed (s : L.prog.St) (i : Nat) : Prop := ∀ k ∈ s.2.s.core, ∀ q ∈ s.2.s.pend, L.unaid q.aid = i → loose (E := L.env s.1) s.2.s k q = true
theorem debt_new {P : HushGames.Prog N} {w : World P} {h : HushGames.Host P} {i a lg v ag en} (n : ∀ r ∈ w.recs, r.use = true → r.id ≠ i) (s : h.grp = none) (d : en ∈ HushGames.debt G w h i (.pay a false lg v) ag) :
    h.ready G w = true ∧ (h.own, i) ∈ w.means ∧ en = w.best.length + N.life := by
  simp only [HushGames.debt, Option.mem_def, Option.ite_none_right_eq_some] at d; obtain ⟨r, d⟩ := d
  rw [filter_eq_nil_iff.2 fun r m => by have m := mem_filter.1 m; simp [n r m.1 (Bool.and_eq_true_iff.1 m.2).1]] at d
  simp only [getLast?_nil, Option.ite_none_right_eq_some, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, HushGames.Host.g, s, Option.bind_none, Option.map_none, Option.getD_none] at d
  obtain ⟨p, m, u⟩ := countP_pos_iff.1 d.2.1.1.2; obtain ⟨j, -, m⟩ := mem_filterMap.1 m; simp only [HushGames.Host.who, HushGames.Host.g, s, Option.bind_none, Option.elim, Option.ite_none_right_eq_some, Option.some.injEq] at m
  exact ⟨r, m.2 ▸ by simpa using u, d.2.2.symm⟩
include Λ O H B
/-- OPENS, new act. Cuts: Easy, Room; if unsure, all that it asked for is mined -/
theorem opens_new {co i a lg v ag hd κ n} (m : HushGames.Mid U G z w) (wi : WInv U G w) (ci : CI w) (mh : h ∈ w.hosts) (j : J S U G w h.e V) (kl : KL S U G w h.e []) (ko : KO S U A w h.e []) (go : GO S U G A w) (dr : Drawn U G w)
    (sn : ∃ s ∈ z.snaps, s.own = h.own ∧ s.grp = h.grp ∧ s.born = h.born) (s1 : h.grp = none) (cw : U.word co) (ac : w.acts[i]? = some (.pay a false lg v)) (hh : hd = [] ∨ 0 ∈ hd)
    (cd : ∀ n < E.accts, ∃ d, (0, d) ∈ h.st.2.s.cards ∧ (L.fn h.st.1).cdAcct d = n) (gz : GZ L h.st.1 X w.chains κ h.st.2.e h.st.2.fs h.st.2.s.z n)
    (rdy : (HushGames.slp w h).ready G w = true → LitZ L h.st.1 h.st.2.s.z w.best ∧ h.st.2.s.seen = 1000 * w.now ∧ h.st.2.s.z.on w.now)
    (nw : ∀ r ∈ w.recs, r.use = true → r.id ≠ i) (un : ag = false ∨ h.ln.mix = false ∧ ∀ y ∈ h.ln.know, y.2 ∈ mined (w.best.take (w.best.length - h.born)))
    (ez : ∃ k ∈ h.accs G w, N.avk k.1 = a.src ∧ (∃ f, (∀ r ∈ w.recs, f r = false → Freed h.st r.id) ∧ Easy dust k.1 h.born w.best a (HushGames.locked w { h with ln.stop := [], ln.nay := [] } w.best.length f)) ∧ Room k.1 w.best a lg) : HushGames.Opens G w h co (.act i (.pay a false lg v) ag hd) := by
  intro en d; obtain ⟨r, mn, rfl⟩ := debt_new nw (by unfold HushGames.slp; split <;> exact s1) d; refine ⟨by unfold HushGames.slp at mn; split at mn <;> exact mn, ?_⟩
  have nz : w.now ≠ 0 := by simp only [HushGames.Host.ready, Bool.and_eq_true, decide_eq_true_eq] at r; omega
  obtain ⟨lz, se, on⟩ := rdy r; obtain ⟨ky, my, ay, ⟨ff, fe, ez⟩, rm⟩ := ez; have tr := mid_tr wi.wf m h (mem_append_left _ mh); have ua := (m.fin.ins.le m.le).act
  have ub := wi.ch _ ci.best; obtain ⟨jo, ju, jm⟩ := j; have kk := kl.asked; have kp : ∀ k ∈ h.st.2.s.sig.kv, ∀ p ∈ h.st.2.s.sig.pl, Old w h.e p := fun k u p y => (ko.pl k u p y).resolve_right fun n => by simpa using n.1
  change U.st h.st at ju; change KK S U G w _ h.st.2 _ at kk; change M S U G w _ h.st.2 V at jm; change Own G w _ h.st.1 at jo
  obtain ⟨g, b, hs⟩ : ∃ g b, h.st = ⟨g, b⟩ := ⟨_, _, rfl⟩; rw [hs] at fe cd gz lz se on tr ju jo jm kk kp ⊢; dsimp only at cd gz lz se on tr jo jm kk kp; obtain ⟨_, mk, vi, tk, -⟩ := lz; obtain ⟨k, o, rfl⟩ := Option.map_eq_some_iff.1 mk; have kv := kv_mem o
  have gc : g.grp = none ∧ g.born = h.born := by rw [jo.cfg]; simp [HE.cfg, HE.g, HushGames.Host.e, s1]
  have vw : k.v = viewOf k.k (keptOf L S g k.k w.best) := (jm.view Λ wi kv ci.best (vi.tip H).symm).1; have bo := born_ok Λ wi ci m.le m.fin sn jo jm kv _ ci.best; have hk := (jm.key _ kv).1
  obtain ⟨c, mc, at', -, u, mu, vu, uc⟩ := gz.2 _ mk; obtain ⟨-, rfl, -⟩ := uc.resolve_left fun y => tk y.1; cases Λ.uq _ _ (wi.ch _ mc) ub ((vu.tip H).symm.trans (vi.tip H))
  have st : Sit S G X { b with out := [] } k w.best co i a lg v := ⟨⟨b, ju, rfl, rfl⟩, gc.1, o, hk, jm.crd wi jo kv, ub, bo, vw, at', cw, ua _ _ ac⟩
  obtain ⟨x, ax, ag', cn⟩ := B.can (1000 * w.now) st ((jm.keys Λ wi jo kv).1 ▸ mem_map_of_mem my) ay (gc.2 ▸ ez) rm; have ai := (Λ.P.aid (.act ax)).1
  have fl (q) (y : q ∈ b.s.pend) := (kk.pl _ kv).1 _ (mem_map_of_mem y)
  have rc (q) (y : q ∈ b.s.pend) : ∃ r ∈ w.recs, r.use = true ∧ r.id = L.unaid q.aid ∧ L.prog.about r.q = L.up (E.txid q.plan) := by simpa [World.asked, and_assoc] using (fl q y).2.2
  have hq {r} (y : r ∈ w.recs) (u : r.use = true) := let ⟨n, y⟩ := mem_iff_getElem?.1 y; Exists.intro n (go.ur n r y u).2
  have inj {s t} (e : L.up s = L.up t) : s = t := by rw [← Λ.C.du s, e, Λ.C.du]
  have ne (q) (y : q ∈ b.s.pend) : q.aid ≠ L.aid i := fun e => let ⟨r, p, u, t, _⟩ := rc q y; nw r p u (by rw [t, e, Λ.C.aid (ua _ _ ac)])
  have frs {l q} (p) (f : fileOf (cxt { b with out := [] } (1000 * w.now) co) b.s k x l = some q) : ∀ r ∈ w.recs, r.use = true → L.prog.about r.q ≠ L.up (E.txid q.plan) := fun r y u e => by
    obtain ⟨_, g', k', _, _, _, p', e1, e2, ⟨-, pl, -, ⟨n, _, _, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, -⟩, -⟩, -⟩ := hq y u; dsimp only at e1 e2; rw [e1] at e
    cases (B.fresh _ st ax p f).2.2 (ua _ _ b1) b2 b3 pl (inj ((Λ.P.about ..).1.symm.trans e)); exact nw r y u (by rw [e2, b4, Λ.C.aid (ua _ _ ac)])
  have c0 (d) (y : d ∈ b.s.cards) : d.1 = 0 := by have : d.1 < (g.grp.map (·.2.2)).getD 1 := (jm.inv.sig.en.crd d y).1; rw [gc.1] at this; exact Nat.lt_one_iff.1 this
  have op : Opn (cxt { b with out := [] } (1000 * w.now) co) b.s k x := by
    obtain ⟨k', o'⟩ := (on_iff (E := L.env g) (s := b.s) (c := cxt { b with out := [] } (1000 * w.now) co)).1 (by rw [Nat.mul_div_cancel_left _ (by omega)]; exact on); cases o.symm.trans (on_corz o')
    refine ⟨o', ai ▸ ne, ag', fun _ _ => B.rd .., fun t y e => ?_, fun l q p f _ => ?_, ?_⟩
    · obtain ⟨q, y, u⟩ := mem_map.1 (tr t y).1; simpa [u] using find?_eq_none.1 e q y
    · obtain ⟨a1, a2, a3, a4⟩ := B.new _ st ax p.held f (B.fresh _ st ax p f).1; obtain ⟨d, d1, d2⟩ := cd _ a3; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 f
      exact ⟨a1, decide_eq_false (Nat.not_le.2 a2), _, d1, d2, rfl, a4 ▸ nofun⟩
    obtain ⟨q, f⟩ := Option.ne_none_iff_exists'.1 (cn fun e _ nl => all_eq_true.2 fun q y => by
      cases vq : k.v.void q; rotate_left; simp
      cases me : meets 0 [e] q; simp
      obtain ⟨r, r1, r2, r0, r3⟩ := rc q y; cases fr' : ff r; (have := fe r r1 fr' k o q y r0.symm; simp [show loose (E := L.env g) b.s k q = true from this]); obtain ⟨_, g', k', _, _, d, p', e1, -, ⟨-, pl, -, ⟨n, _, _, _, _, _, _, _, _, _, _, _, b1, b2, b3, -⟩, -⟩, ca, cr, -⟩ := hq r1 r2; dsimp only at e1 cr
      have tx := inj ((Λ.P.about ..).1.symm.trans (e1 ▸ r3 :)); have sm := O.same (fl q y).2.1 pl tx.symm
      obtain ⟨_, -, -, sc, -⟩ := dr r r1 r2 _ _ (congrArg (·.2) e1); obtain ⟨s, sc⟩ := Option.ne_none_iff_exists'.1 sc; obtain ⟨u, u1, _, u2⟩ := go.sb.scr r r1 s sc
      obtain ⟨t, rfl, -, -, tl⟩ := Λ.P.fits (ua _ _ b1) b2 b3 pl (cr u u1) ca (e1 ▸ u2); have tl := tl _ (sm.2 _ (alive (vw ▸ vq)))
      have : w.best.length ≤ w.till (L.prog.about r.q) := Nat.le_trans tl (HushGames.le_till (mem_map.2 ⟨r, mem_filter.2 ⟨r1, by simp⟩, by simp [HushGames.Rec.till, HushGames.Rec.pay, sc]⟩))
      refine absurd (mem_flatMap.2 ⟨r, r1, ?_⟩) nl; rw [if_pos (by simp [r2, this, fr']), e1]
      show _ ∈ L.ins _; rw [(Λ.P.about ..).2]; exact mem_map_of_mem (sm.1.mem_iff.1 (by simpa [meets] using me)))
    have p : Picked (cxt { b with out := [] } (1000 * w.now) co) b.s k x _ := .inl rfl
    have tx (y) (u : y ∈ b.s.pend) : E.txid y.plan ≠ E.txid q.plan := fun e => let ⟨r, r1, r2, _, r3⟩ := rc y u; frs p f r r1 r2 (e ▸ r3)
    exact ⟨q, f, find?_eq_none.2 fun y u e => tx y u ((B.fresh _ st ax p f).2.1 y u (of_decide_eq_true e)), tx⟩
  obtain ⟨_, y, r, _, _, ⟨_, _, _, _, _, ⟨rfl, l, q, p, f, rfl⟩, rfl⟩, t⟩ := act_new (h := { b with out := [] }) (ag := ag) H.hint se o ax (fun d y => c0 d y ▸ hh) (fun q y e => absurd e (ne q y)) nz ai op (un.imp_right fun un q y => by
    have := un.2 _ ((kp _ kv _ (mem_map_of_mem y)).2 un.1)
    obtain ⟨t, t1, t2⟩ := (Λ.C.txid hk ub bo (fl q y).2.1 (fl q y).1).2 (gc.2 ▸ this)
    have : k.v.mined.any (·.1 = E.txid q.plan) = true := by rw [vw, viewOf_eq]; exact stamp_any.2 ⟨_, mem_map_of_mem t1, t2⟩
    exact Bool.and_eq_false_iff.2 (.inl (Bool.and_eq_false_iff.2 (.inr (all_eq_false.2 ⟨q, y, by simp [this]⟩)))))
  obtain ⟨d, y', rfl⟩ := mem_map.1 y; rw [c0 d y', show L.unaid _ = i from ai ▸ Λ.C.aid (ua _ _ ac)] at t
  refine ⟨_, t, Option.isNone_iff_eq_none.2 (find?_eq_none.2 fun r y e => ?_), fun _ _ _ _ => .inr ⟨rfl, ez.1⟩⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at e; exact frs p f r.1 (fst_mem_of_mem_zipIdx y) e.1 (e.2.trans (Λ.P.about ..).1)
omit Λ O H B
theorem CoverOpens.le {v p q} (x : Le w v) (a : Root G w p q) : Root G v p q := fun t m s u e => let ⟨q, s, y, b, c⟩ := a t m s u e; ⟨q, s, y, x.ap b, c⟩
theorem dev_some {p q co} (l : p < G.seeds.length) (a : Root G w p q) (d : Dv U G p q) (c : U.word co) : devB G w p q co ≠ none := by
  have s := getElem?_eq_getElem l; obtain ⟨y, t, e1, e2⟩ := d _ s co c; rw [devB, s, Option.bind_some, if_pos, show L.prog.dev _ q co = some y from e1]; (show (N.read y.1).map _ ≠ none; rw [e2]; nofun)
  refine all_eq_true.2 fun x m => ?_; by_cases e : x.2 = N.mac G.seeds[p] x.1; rotate_left; simp [e]
  obtain ⟨_, _, _, ⟨_, b⟩, n, g⟩ := a x m _ s e; obtain ⟨r, u, v⟩ := mem_map.1 b; simp only [HushGames.Rec.ess, Prod.mk.injEq] at v; obtain ⟨v1, rfl, -, -, v2⟩ := v
  refine Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨r, u, ?_⟩)); simp only [v1, v2, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, all_eq_true, bne_iff_ne, Option.join_some, Option.any_some, contains_iff_mem]
  exact ⟨fun t o i => n (i ▸ mem_map_of_mem o), g⟩
theorem Drawn.to {v} (d : Drawn U G w) (x : Le w v) (n : ∀ r ∈ v.recs, r.e ∈ w.recs.map (·.e) ∨ r.use = false) : Drawn U G v := fun r m u j y e => by
  obtain ⟨s, a, t⟩ := mem_map.1 ((n r m).resolve_right (by simp [u])); have q : s.q = r.q := congrArg (·.q) t
  obtain ⟨p, b, c, f, g, k⟩ := d s a ((congrArg (·.use) t).trans u) j y (q ▸ e); exact ⟨p, (congrArg (·.who) t).symm.trans b, c, (show s.scr = r.scr from congrArg (·.scr) t) ▸ f, q ▸ CoverOpens.le x g, q ▸ k⟩
theorem Drawn.answer (d : Drawn U G w) {k co no} (c : U.word co) : Drawn U G (HushGames.answer G w k co no) := by
  have l := HushGames.answer_le (E := G) (w := w) (k := k) (co := co) (no := no); revert l; unfold HushGames.answer; split; exact fun _ => d; split; exact fun _ => d
  rename_i r a _ p b; simp only [HushGames.ring_def]; intro l t m u j y e; rcases mem_or_eq_of_mem_set m with m | rfl
  · exact (d t m u j y e).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, CoverOpens.le l z.2.2.2.1, z.2.2.2.2⟩
  obtain ⟨o, z1, z2, -, z3, z4⟩ := d r (mem_of_getElem? a) u j y e; cases z1.symm.trans (Option.filter_eq_some_iff.1 b).1
  exact ⟨_, z1, z2, mt Option.map_eq_none_iff.1 (dev_some z2 z3 z4 c), CoverOpens.le l z3, z4⟩
include B in
theorem Drawn.emit (sg : G.grps = []) {i co x y l} (a : Hot S U G z w i h V) (le : Le (HushGames.emit G i co w y) z) (f : Fact U G w h.e x h.st.2 y) (kl : KL S U G w h.e l) (d : Drawn U G w) : Drawn U G (HushGames.emit G i co w y) := by
  have wv := (HushGames.emit_fm (E := G) i co w y).le
  by_cases n : ∀ m j q, y ≠ .ask m j q; exact d.to wv fun r m => .inl (mem_map_of_mem ((HushGames.emit_once (E := G) (co := co) a.at' n).2.1 ▸ m))
  simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m, j, q, rfl⟩ := n
  have ee : HushGames.emit G i co w (.ask m j q) = HushGames.onAsk G w i h ((w.chain (L.prog.tip h.st)).getD []) co m j q := by unfold HushGames.emit; rw [a.at']
  obtain ⟨-, ⟨r, r1, r2, r3, -⟩, -⟩ := HushGames.ask_once (E := G) (m := m) (id := j) (q := q) (c := (w.chain (L.prog.tip h.st)).getD []) (co := co) a.at'; rw [← ee] at r1
  intro t mu u j' y e; rcases mem_append.1 (r1 ▸ mu) with s | s; exact (d t s u j' y e).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, CoverOpens.le wv z.2.2.2.1, z.2.2.2.2⟩
  cases mem_singleton.1 s; have rq : r.q = q := congrArg (·.2.2.1) r2; have rw' : r.who = h.who G m := congrArg (·.2.2.2.1) r2; have ui := a.fin.ins.le le; rw [rq] at e ⊢
  cases f with
  | dull d => exact d.elim | key p => cases e; exact p.elim | shw => cases e
  | @press k0 p _ c a' rd lt pm md cd =>
    obtain ⟨lt1, ap⟩ := a.j.m.inv.sig.en.crd _ md
    have eg : h.e.g G = none := Option.eq_none_iff_forall_not_mem.2 fun _ m => nomatch sg ▸ h.e.mem m
    have g0 : h.st.1.grp = none := (congrArg Cfg.grp a.j.own.cfg).trans (Option.map_eq_none_iff.2 eg)
    have m0 : m = 0 := by have : m < (h.st.1.grp.map (·.2.2)).getD 1 := lt1; rw [g0] at this; exact Nat.lt_one_iff.1 this
    have wh : h.e.who G m = some h.own := by rw [HE.who, eg, m0]; rfl
    have ti := a.j.m.tie a.wi lt.1 md wh; rw [g0] at rq r3 wv ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, b1, b2, b3, -⟩ := a.j.m.blt lt.1 pm
    obtain ⟨dv, tg⟩ := B.dev ((a.fin.ins.le a.le).act _ _ b1) b2 b3 g0 (((kl.2.pl _ lt.1).1 p pm).2.elim (·.1) (·.1)) (ti.2.2.imp_right fun ⟨l, x, _, y⟩ => ⟨⟨l, x, y⟩, ti.1⟩) cd (rq ▸ ui.rq r mu _ (rw'.trans wh))
    obtain ⟨q0, s0, y0, ap⟩ := ap _ wh; obtain ⟨-, _, -, _, _, -, d0, -⟩ := (a.wi.ap ap).1.1
    have rt : Root G w h.own _ := fun t o _ _ _ => ⟨q0, s0, _, ap, by rw [show L.prog.tags q0 = [] from B.tag d0]; nofun, tg t o⟩
    exact ⟨_, rw'.trans wh, a.j.own.own.1, by rw [r3]; unfold HushGames.scr; rw [show h.who G m = _ from wh]; exact mt Option.map_eq_none_iff.1 (dev_some a.j.own.own.1 rt dv ui.gen), CoverOpens.le wv rt, dv⟩
include B in
def plugD (sg : G.grps = []) (p : Plug S U G) (kl : ∀ {w e V l}, p.K w e V l → KL S U G w e l) : Plug S U G := { p with
  Gl w := p.Gl w ∧ Drawn U G w
  nil := ⟨p.nil, fun _ m => nomatch m⟩
  eqv a := ⟨.imp (p.eqv a).1 (·.to a.le fun _ m => .inl (a.same.2.2.2.2.1 ▸ mem_map_of_mem m)), (p.eqv a).2⟩
  soft a b c := .imp (p.soft a b c) (·.to a.le fun r m => let ⟨_, e, q⟩ := a.recs; (mem_append.1 (e ▸ mem_map_of_mem m)).imp_right fun m => (q r.e m).2.1)
  answer c wi l f := .imp (p.answer c wi l f) (·.answer c)
  mine q s m u d wi ci l f := .imp (p.mine q s m u d wi ci l f) (·.to q.le fun _ x => .inl (mem_map_of_mem (HushGames.mine_eq.1 ▸ x)))
  boot wi j g := p.boot wi j g.1
  step l f s g := p.step l f s g.1
  emit a l f c g k := ⟨⟨(p.emit a l f c g.1 k).1, g.2.emit B sg a l f (kl k)⟩, (p.emit a l f c g.1 k).2⟩ }
include Λ in
theorem rest_mid (p : Plug S U G) (f : G.wf = true) (m : HushGames.Mid U G z w) : Rest p w none ∧ WInv U G w := m.ind (I := (Rest p · none)) f (Plug.rest Λ f .nil) fun w v z r wi pr l fin => by
  have wv := pr.winv (fin.ins.le l) wi; have ci := pr.ci Λ.uq wi.ch r.ci; have pl := pr.le; have pr' := pr
  cases pr with
  | soft a => exact r.soft Λ pl wi wv ci a.same.2.2.2.1 a.vault (p.soft a wi wv r.gl) a.same.2.2.1 a.hosts
  | feed a b c => exact feed_rest Λ r wi a b c l fin | boot a => exact boot_rest Λ r wi a l fin
  | @answer k co no c => obtain ⟨a, b, -⟩ := HushGames.answer_eq (E := G) (w := w) (k := k) (co := co) (no := no); generalize hv : HushGames.answer G w k co no = v at a b pl wv ci ⊢; exact r.soft Λ pl wi wv ci a.2.2.2.2.1 (by rw [a.2.2.2.2.2.2.1]; exact fun _ => id) (hv ▸ p.answer c wi l fin r.gl) a.2.2.2.1 (HushGames.hosts_e b)
  | @mine x y _ _ c u o sg d =>
    obtain ⟨a, b⟩ := HushGames.mine_e (E := G) (w := w) (c := x) (b := y); exact r.soft Λ pl wi wv ci a.2.2.2.2.1 (by rw [a.2.2.2.2.2.2.1]; exact fun _ => id)
      (p.mine pr' ⟨_, _, u, o, sg⟩ c ⟨⟨_, _, u, o⟩, wi.ch _ c⟩ (fun e m => HushGames.under_sfx Λ.uq (U.ch_drop _ (wi.ch e m)) (wi.ch _ c) (d e m)) wi r.ci l fin r.gl) a.2.2.2.1 (HushGames.hosts_e b)
variable (G w h dust Room) in
/-- The cut on an act: new id; if unsure, all that the line asked for is mined; Easy without the notes of live requests, but for acts whose files the host has let go (Freed); Room -/
def Plain (i : Nat) (a : HushGames.Pay N.I) (lg ag : Bool) : Prop := (∀ r ∈ w.recs, r.use = true → r.id ≠ i) ∧ (ag = false ∨ h.ln.mix = false ∧ ∀ y ∈ h.ln.know, y.2 ∈ mined (w.best.take (w.best.length - h.born))) ∧
  ∃ k ∈ h.accs G w, N.avk k.1 = a.src ∧ (∃ f, (∀ r ∈ w.recs, f r = false → Freed h.st r.id) ∧ Easy dust k.1 h.born w.best a (HushGames.locked w { h with ln.stop := [], ln.nay := [] } w.best.length f)) ∧ Room k.1 w.best a lg
include Λ O H B in
/-- OPENS inside the move that says the act; cd: from the key phase -/
theorem opens_mid (Sg : LawS S U G) (Nm : HushGames.LawN U G) (st : E.stream = true) (f : G.wf = true) (sg : G.grps = []) {n co i a lg v ag hd κ m} (mz : HushGames.Mid U G z w) (le : Le (HushGames.feed G n co w (.act i (.pay a false lg v) ag hd)) z) (mh : w.hosts[n]? = some h)
    (po : HushGames.Pot (syncS H X st) κ w h m) (s1 : h.grp = none) (cw : U.word co) (ac : w.acts[i]? = some (.pay a false lg v)) (hh : hd = [] ∨ 0 ∈ hd)
    (cd : ∀ n < E.accts, ∃ d, (0, d) ∈ h.st.2.s.cards ∧ (L.fn h.st.1).cdAcct d = n) (pl : Plain G w h dust Room i a lg ag) : HushGames.Opens G w h co (.act i (.pay a false lg v) ag hd) := by
  obtain ⟨r, wi⟩ := rest_mid Λ (plugD B sg (plugO (A := False) Λ Sg O Nm (plugS Λ Sg) nofun) (·.2.1)) f mz; obtain ⟨V, j, -, kl, ko⟩ := r.hosts h (.inr ⟨n, nofun, mh⟩)
  obtain ⟨t, d⟩ := HushGames.feed_fed (E := G) (co := co) (x := .act i (.pay a false lg v) ag hd) mh
  refine opens_new Λ O H B mz wi r.ci (mem_of_getElem? mh) j kl ko r.gl.1.2 r.gl.2 ⟨t, le.snaps (by simp [d.snaps]), d.cfg.1, d.cfg.2.1, d.cfg.2.2.1⟩ s1 cw ac hh cd po.g (fun y => ?_) pl.1 pl.2.1 pl.2.2
  have e : (HushGames.slp w h).sm = h.sm ∧ (HushGames.slp w h).fair ≤ h.fair := by unfold HushGames.slp; split; exact ⟨rfl, Nat.zero_le _⟩; exact ⟨rfl, Nat.le_refl _⟩
  have s : (HushGames.slp w h).st = h.st := congrArg (·.1) e.1
  exact s ▸ (po.to (fun _ => id) (Nat.le_refl _) e.1 (po.num.le (Nat.le_refl _) e.2 (s ▸ id))).ready (mz.cx f Λ.uq H.wt) y
end LedgerRules.ConsentProgram.Op
#print axioms LedgerRules.ConsentProgram.Op.opens_mid
#print axioms LedgerRules.ConsentProgram.Op.opens_new
