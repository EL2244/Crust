import WalletProgram.UserWords
import WalletProgram.IdOrigins
/-! Owe for the streaming host. BF: what the safety proofs give of a single's host; short is a clause of the cut on moves (LiveCut). -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (Net Cfg Chain Univ Phs World Hon Drew devB sigOk named keyOf spentIn LawL Owe Sends)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
def Bt (k : E.K) (q : E.Q) (i : Nat) (y : HushGames.Pay N.I) (ln lg : Bool) (v : Option Nat) : Prop := U.act i (.pay y ln lg v) ∧ q.aid = L.aid i ∧ ∃ x g a ch ins pl co, Is L k i y ln lg v.isSome x ∧ (L.fn g).build a k ch x ins pl co = some q.plan
def Post (s : L.prog.St) (c : Chain N) : Prop := 1000 * s.2.s.ok ≤ s.2.s.seen ∧ ∀ k ∈ s.2.s.core, k.v = vw L S s.1 k.k c ∧ ∀ q ∈ s.2.s.pend, FndA L S U k.k q.plan
structure BK (w : World L.prog) (h : HushGames.Host L.prog) (k : E.K) : Prop where
  (host : U.host h.st.1 k) (crd : Crds L U G k) (ks : S.ks k = (h.accs G w).map (·.1)) (born : ∀ c ∈ w.chains, Born S h.st.1 k c)
  file : ∀ q ∈ h.st.2.s.pend, U.plan k q.plan ∧ FndA L S U k q.plan ∧ (∃ i y ln lg v, w.acts[i]? = some (.pay y ln lg v) ∧ Bt U k q i y ln lg v) ∧ (w.first (L.up (E.txid q.plan))).isSome ∧ ∀ y ∈ h.st.2.s.pend, y.rid = q.rid → y.aid = q.aid
  held : ∀ j ∈ h.st.2.s.held, Job L U j.1 j.2.q.rid ∧ (∀ y ∈ j.2.w, E.is y.1 j.2.m.w = true) ∧ ∃ q ∈ h.st.2.s.pend, q.rid = j.2.q.rid ∧ ∃ a ch sg fee an, (L.fn h.st.1).prove a k ch q.plan sg fee an = some j.2.m.w
  card : ∀ d ∈ h.st.2.s.cards, d.1 = 0 ∧ CardOk L U G h.st.1 k h.own d.2 ∧ (∀ e ∈ h.st.2.s.cards, (L.fn h.st.1).cdAcct e.2 = (L.fn h.st.1).cdAcct d.2 → e = d) ∧
    ∀ sd r a p rd co pg y z, let q := (h.st.1.grp, Req.press r (E.req a k p rd d.2)); G.seeds[h.own]? = some sd → U.rq h.own q → U.word co → L.dev sd q co = some (pg, y) → N.read pg = some z → devB G w h.own q co = some (z, y) ∧ Drew U G h.own q z y
structure BF (tk : Nat → Prop) (w : World L.prog) (h : HushGames.Host L.prog) : Prop where
  post : ∀ c ∈ w.chains, LitZ L h.st.1 h.st.2.s.z c → Post S U h.st c
  key : h.grp = none → h.st.1.grp = none ∧ h.own < G.seeds.length ∧ ∀ k ∈ h.st.2.s.core, BK S U G w h k.k
  know : ∀ y ∈ h.ln.know, (w.first y.2).isSome
  use : ∀ x, ∀ r ∈ w.first x, ∃ k p, U.plan k p ∧ FndA L S U k p ∧ x = L.up (E.txid p) ∧ L.prog.ins r.1.q = (E.ins p).map L.up
  one : ∀ i j x a lg v, U.act i (.pay a false lg v) → w.asked i x → w.asked j x → j = i
  sole : ∀ p a l l', named G w p a l → named G w h.own a (true, l') → p = h.own
  own : ∀ sd j, G.seeds[h.own]? = some sd → j < N.accts → ∀ k ∈ keyOf G w (N.avk (N.one sd j)), h.own ∈ k.2.1
  old : ∀ z n co x m i r, w.hosts[n]? = some h → HushGames.Pre G w h x → U.word co → HushGames.Le (HushGames.feed G n co w x) z → HushGames.Fin U G z → h.armed ≠ [] → (∀ a g hd, x ≠ .act i a g hd) → .ask m i r ∈ (L.prog.step h.st w.now co x).2 → (w.first (L.prog.about r)).isSome
  short : ∀ (i : Nat) a lg v, tk i → w.acts[i]? = some (HushGames.Act.pay a false lg v) → lg = false
  nay : ∀ z ∈ w.recs, z.lie = false → ∀ a x, ∀ q ∈ h.st.2.s.pend, z.q = (a, .press q.rid x) → z.use = true ∧ w.asked z.id (L.up (E.txid q.plan)) ∧ w.asked (L.unaid q.aid) (L.up (E.txid q.plan))
variable {S U G} {X : LawEg L U} (C : LawC L S U) (P : LawP L S U G) (Y : LawD L S U G X) (H : LawSy L S U) {A : LawL U G} (O : LawO L S U G A) (d : Debt L S U G Y.calm Y.tk)
def Ph (s : L.prog.St) (t : Nat) (σ : N.I × N.I → Prop) (top : Nat) (φ : Phs) : Prop := ∃ h : Host L d.g, s = ⟨d.g, h⟩ ∧ (∀ z, (∀ sd ∈ G.seeds, N.mine sd (G.grps.map (·.label)) z.1 = false) → σ z) ∧
  ∃ q hd c, d.Due c ∧ (∀ k ∈ h.s.core, k.v = vw L S d.g d.k c) ∧ Trk (win C P Y d) h.s q hd ∧ Sh (law C P Y d) (Sgd (E := E) L U σ d.k d.p) top (vw L S d.g d.k c) (1000 * t) q hd φ ∧ (Past c.length φ ∨ ∀ u, t ≤ u → Off h.s u)
theorem SingleHostDue.mono {B B' : N.I × N.I → Prop} {k p l} (m : ∀ x, B x → B' x) (a : Sgd L U B k p l) : Sgd L U B' k p l := ⟨a.1, a.2.1, fun y u => let ⟨a, b, c, d, e, f, g, h, i, j⟩ := a.2.2 y u; ⟨a, b, c, d, e, f, g, h, fun z n => m z (i z n), j⟩⟩
theorem Off.up {g} {s : State (L.env g)} {t u} (o : Off s t) (k : s.ok ≤ t) (l : t ≤ u) : Off s u := fun c e => by
  cases h : s.on c; rfl; obtain ⟨j, a, b, x, y, z⟩ := on_iff.2 ⟨_, h⟩; have : clock t s.ok ≤ clock (c.now / 1000) s.ok := by unfold clock; split <;> split <;> omega
  obtain ⟨_, i⟩ := (on_iff (c := { c with now := 1000 * t })).1 ⟨j, a, b, by simpa [State.z] using Nat.le_trans this x, by simpa [State.z] using young_le this y, z⟩; cases (o _ rfl).symm.trans i
include C in
theorem vw_tip {g k c} : (vw L S g k c).tip = L.dn (HushGames.tipOf c) := by
  rw [vw, tip_eq]; cases c; (unfold keptOf; split <;> exact (C.du _).symm.trans (congrArg L.dn C.gen)); obtain ⟨y, e⟩ := kept_cons (L := L) (S := S) (g := g) (k := k) (b := ‹_›) (c := ‹_›); rw [e]; rfl
include H in
theorem shl : Shl (law C P Y d) (L.up (E.txid d.p)) :=
  ⟨fun _ => .rfl, P.form, fun _ _ _ _ _ rd co cm f => let ⟨a, b, c, e⟩ := f.prv C P Y d; ⟨by rintro rfl; exact f.make C P Y d cm.2.2.2.1 _ rd co, fun w m _ => ⟨_, _, _, _, rd, co, _, m, c, e, a, b⟩⟩,
    H.hint, P.lives _, by rintro _ ⟨c, -, rfl⟩; exact (vw_ok c).1⟩
theorem feeds_rng {D hs} : ∀ {a l c}, Feeds L D hs a l c → l.map (·.1) = range' a.length l.length ∧ (l = [] → a = c) := fun f => by
  induction f with | nil => exact ⟨rfl, fun _ => rfl⟩ | cons _ _ _ _ _ i => exact ⟨by simp [range'_succ, i.1], nofun⟩
/-- a form that leaves on c is good on b -/
theorem gd_ok {σ top c b w fee} (nm : ∀ z, (∀ sd ∈ G.seeds, N.mine sd (G.grps.map (·.label)) z.1 = false) → σ z) (g : Gd (law C P Y d) (Sgd (E := E) L U σ d.k d.p) top (vw L S d.g d.k c) w fee) (u : d.Due c) (v : d.Due b) (e : c <:+ b)
    (kn : (L.env d.g).known (b.length + 1) = true) (o : ∃ g s, ∃ h : Host L g, U.st ⟨g, h⟩ ∧ .send s (L.form w) ∈ h.out) : let f := L.form w
    (∃ s, N.takes b f = some s ∧ ∀ z ∈ s, σ z) ∧ N.fee f = fee ∧ fee ≠ 0 ∧ top ≤ fee ∧ (¬(c.take L.bound.1).all N.full ∨ top < fee ∨ N.top f ≤ fee ∨ d.a.cap < 2 * fee) := by
  obtain ⟨q, h, ρ, k, kv, cm, f, rfl, ⟨is, q0, _, _, _, _, _, _, m1, m2, m3, m4, m5⟩, lv, -, tl, sl⟩ := g; obtain ⟨pr, fe, -⟩ := f.prv C P Y d; obtain ⟨j, ⟨jv, je, jl⟩, ⟨an, -, -, ac, -⟩, fz, -⟩ := f
  obtain ⟨l, p, r, a, -⟩ := Lst.aim Y d jl (vw_W C P Y d jv).1; have an := an.trans a; have x := Ext.trans je (vw_ext e); have ln := x.1.length_le; rw [(vw_ok b).2.1] at ln; have T := Y.aim d p v.2.2.2.1 (by omega); rw [← an] at T
  obtain ⟨⟨s, t1, t2⟩, -⟩ := Y.valid (q := { q with plan := d.p, first := h.m.an }) ⟨d, rfl⟩ d.host d.hon v.1 v.2.2.1 d.plan d.fnd kn (v.2.2.2.2.2 _ rfl) T.2.2.1.2 T.2.2.1.1 T.1.1
    (by have := (x.2 _ (by have := T.1; omega)).2.trans ac; rwa [(vw_ok b).2.2.2, getElem?_toArray, getElem?_map] at this) pr cm.2.2.2.2.1 is ⟨q0, _, _, _, _, _, _, m1, m2 ▸ d.plan, m2 ▸ m3 ▸ m4, m2 ▸ m3 ▸ cm.2.2.2.2.1, m2 ▸ m5⟩ o
  have F := Y.fee d pr fe is; refine ⟨⟨s, t1, fun z m => (t2 z m).elim id (nm z)⟩, F.1, fz.2, tl, ?_⟩
  rcases sl with sl | sl | sl; exact .inr (.inl sl); rotate_left; exact .inr (.inr (F.2 sl))
  have bn := Nat.lt_of_lt_of_le (Y.one d).2.2.1 u.2.2.2.1.1; cases c; cases bn; rename_i y c; refine .inl fun z => ?_; rw [Y.par.2.1, take_succ_cons, all_cons, Bool.and_eq_true] at z
  cases i : (vw L S d.g d.k (y :: c)).chain.head?; (have := (vw_ok (L := L) (S := S) (g := d.g) (k := d.k) (y :: c)).2.1; rw [head?_eq_none_iff.1 i] at this; cases this)
  exact sl _ i (Y.full d.host u.1 (Nat.le_of_lt_succ bn) z.1 i)
include H in
theorem am_of {D n κ co c} {h b : Host L d.g} (cx : ∀ c ∈ D, U.ch c) (uq : ∀ a b, U.ch a → U.ch b → HushGames.tipOf a = HushGames.tipOf b → a = b) (u : d.Due c) (w : U.word co) (l : LitZ L d.g h.s.z c) (g : GZ L d.g X D κ h.e h.fs h.s.z n) (v : ∀ k ∈ h.s.core, k.k = d.k ∧ k.v = vw L S d.g d.k c)
    (e : b.e = h.e) (s : b.s = h.s) : AmH (win C P Y d) (L.dn co) (vw L S d.g d.k c) b ∧ X.At h.e true c := by
  obtain ⟨k, m, vi, t, -⟩ := l; obtain ⟨a, ma, at', -, y, my, vy, z⟩ := g.2 k m; obtain ⟨-, rfl, -⟩ := z.resolve_left (t ·.1); cases uq _ _ (cx _ my) u.1 ((vy.tip H).symm.trans (vi.tip H))
  refine ⟨fun n hs sg pf _ j mj => ?_, at'⟩; rw [s] at mj; refine ⟨(v j mj).2, ⟨_, u, rfl⟩, fun a ua x => ?_, fun x r => ⟨r, _, _, co, _, d.host, w, u.1, by rw [coin, (v j mj).1, vw_tip C]⟩⟩
  cases uq _ _ u.1 ua.1 (by rw [← C.ud (HushGames.tipOf _), ← vw_tip C, x, vw_tip C, C.ud]); exact ⟨_, hs, sg, pf, e ▸ at', rfl⟩
theorem xok {tk w σ q hd} {x : HushGames.In N (Msg E L.Em) (Gp N × Req E) (Rep E)} {hh : HushGames.Host L.prog} {h : Host L d.g} (e : hh.st = ⟨d.g, h⟩) (B : BF S U G tk w hh) (gn : hh.grp = none) (us : U.st ⟨d.g, h⟩) (t : Trk (win C P Y d) h.s q hd) (i : HushGames.Inp U w d.i σ x) (n : (∀ a b c m, x ≠ .net a b c (.eng m)) ∧ x ≠ .tick) :
    XOk (law C P Y d) (Sgd (E := E) L U σ d.k d.p) { h with out := [] } x := by
  obtain ⟨k, ck, kk, -⟩ := t.arm; have K := (B.key gn).2.2; have ny := B.nay; have on1 := B.one; obtain ⟨own, grp, born, upto, st, ln, armed, last, got, ok, began, heard, gots, once, shown, gets, fair, passes, beat, on, file⟩ := hh; cases e
  have K := K k ck; rw [show k.k = d.k from kk] at K; have ne {j a} (u : U.act j a) (z : j ≠ d.i) : L.aid j ≠ L.aid d.i := fun e => z (by rw [← C.aid u, e, C.aid d.act])
  unfold XOk; split
  · have z := ne i.2.1 i.1; refine ⟨filter_eq_nil_iff.2 fun y m => by rw [(K.card y m).1]; rcases i.2.2 with u | u <;> simp [u], fun y m => ?_, fun y m a u f _ x r => ?_⟩
    · have a := (P.aid (.act m)).1; exact ⟨a, mt a.symm.trans z, fun p => have b := (Y.word p y).trans a; ⟨b, mt b.symm.trans z⟩⟩
    · have f := file_mem f; obtain ⟨p1, p2, ⟨j, _, _, _, _, -, -, p3, _, _, _, _, _, _, _, p4, p5⟩, -⟩ := K.file u f.1; have := (P.aid (.redo p4 p5 r)).1.trans (p3.symm.trans (((K.file y m).2.2.2.2 u f.1 f.2).trans a))
      exact ⟨this, mt this.symm.trans z⟩
  · exact let ⟨z, _, u⟩ := i; ne u z
  · rintro a y rfl; obtain ⟨z, m, l, e, u⟩ := i; have := ny z m l a y q t.rid.1 (t.rid.2 ▸ e); exact u this.1 (on1 _ _ _ _ _ _ d.act (by have := this.2.2; rwa [t.id.1, show L.unaid (win C P Y d).aid = d.i from C.aid d.act] at this) this.2.1)
  · intro rd y m a g; have {B : N.I × N.I → Prop} (b : ∀ z, σ z → B z) : Sgd L U B d.k d.p [(E.place y.2, ‹E.G›)] := ⟨Nat.le_of_eq (Y.one d).1, by simp, fun z u => by cases mem_singleton.1 u; exact ⟨_, _, [], rd, y.2, _, y.1, h, fun z u => b z (i z u), g, rfl, us, ⟨k, ck, kk⟩, m, a⟩⟩
    exact ⟨⟨this fun _ _ => trivial, rfl⟩, this fun _ => id⟩
  · exact n.1 _ _ _ _ rfl
  · exact n.2 rfl
  · trivial
set_option maxHeartbeats 800000 in
def oweS (st : E.stream = true) (gp : 7 ≤ N.gap) (tk : Nat → Prop) (tt : ∀ i, tk i → Y.tk i) : Owe G (syncS H X st) where
  T := Debt L S U G Y.calm Y.tk; id d := d.i; l0 d := d.c.length; e d := d.en; q d := (d.g.grp, .press d.r (E.req d.o d.k d.p d.rd d.d)); pay d := d.a; calm := Y.calm; Base := BF S U G tk; tk := tk
  Due := Debt.Due; Yes d y := ∃ x, y.1 = .pressed d.r x ∧ ∀ e rd, E.good (L.ora e [] y.2 []) d.k d.p rd d.d x = true; Ph := Ph C P Y; Post := Post S U; Seen s u := 1000 * u ≤ s.2.s.seen; gap := gp
  seen co x v := ⟨fun _ l => (seen_step (Nat.le_trans l v.seen)).1 l, fun e => Nat.le_of_eq ((seen_step (Nat.le_refl _)).2 e).symm⟩
  post B m l := B.post _ m l
  mono := fun l m ⟨h, e, n, q, hd, c, a, b, t, s, p⟩ => ⟨h, e, fun z u => m z (n z u), q, hd, c, a, b, t, s.up (vw_ext suffix_rfl) s.vw (fun _ => SingleHostDue.mono m) (by omega), p.imp_right fun o u x => o u (by omega)⟩
  cap := by
    rintro d _ t σ top φ c ⟨h, rfl, -, q, hd, a, u, v, tr, s, p⟩ ⟨k, m, vi, -⟩; obtain ⟨j, cj, rfl⟩ := Option.map_eq_some_iff.1 m; have ln := (vw_ok (L := L) (S := S) (g := d.g) (k := d.k) a).2.1; have e : c.length = a.length := by rw [← vi.2.2, v j cj, ln]
    refine and_assoc.1 ⟨?_, fun n r z l o => ?_⟩; rotate_left
    · rcases p with p | p; (have := p n r z; omega); obtain ⟨_, i⟩ := (on_iff (E := L.env d.g) (c := ⟨1000 * t, 0, E.gen, L.ora h.e [] [] []⟩)).1 (by simpa using o.2); cases (p t (Nat.le_refl _) _ rfl).symm.trans i
    have r : (law C P Y d).ρ top ≤ 6 ∧ HushGames.lim L.prog top = 19 ∧ top = 0 ∨ (law C P Y d).ρ top = 1 ∧ HushGames.lim L.prog top = 12 ∧ top ≠ 0 := by
      have := Y.grid.2.1 _ _ d.win; unfold HushGames.lim; rw [show L.prog.bound.1 = 19 from Y.par.2.1]; by_cases z : top = 0 <;> simp [z, Win.Law.ρ, law, win, this]
    rw [e, ← ln]; cases s <;> simp only [Phs.res, Phs.new, Y.par.1]
    · have := top0 ‹_› ‹_›; omega
    · have := top0 ‹Cm ..›.2.1 ‹_›; omega
    all_goals omega
  grow := by
    rintro w ⟨own, grp, born, upto, st, ln, armed, last, got, ok, began, heard, gots, once, shown, gets, fair, passes, beat, on, file⟩ d b c t σ top φ B gn ⟨h, ⟨⟩, -, q, hd, a, -, -, tr, -⟩ u ch l r kn sp
    obtain ⟨k, ck, kk, -⟩ := tr.arm; have K := (B.key gn).2.2 k ck; rw [show k.k = d.k from kk] at K; have W : d.W (c.length + 1) := ⟨Nat.le_succ_of_le u.2.2.2.1.1, l⟩; have := (Y.one d).2.2.1; have := u.2.2.2.1.1
    refine ⟨ch, u.2.1.trans (suffix_cons ..), ⟨u.2.2.1, by omega⟩, W, r ▸ u.2.2.2.2.1, Y.grow d u ch W r fun y m x s => ?_⟩
    obtain ⟨z, m', rfl⟩ := mem_map.1 (K.ks ▸ m); obtain ⟨⟨y, i, rfl, -⟩, f⟩ := sp z m' x s; obtain ⟨u1, e1⟩ := Option.isSome_iff_exists.1 (B.know y i); obtain ⟨u2, e2⟩ := Option.isSome_iff_exists.1 (B.know _ (contains_iff_mem.1 kn))
    obtain ⟨k1, p1, a1, a2, a3, a4⟩ := B.use _ _ e1; obtain ⟨k2, p2, b1, -, b3, b4⟩ := B.use _ _ e2; refine ⟨k1, p1, a1, a2, a3, fun j x z => f u1 e1 (L.up j) (a4 ▸ mem_map_of_mem x) u2 e2 (b4 ▸ mem_map_of_mem ?_)⟩
    exact (O.same d.plan b1 ((C.du _).symm.trans ((congrArg L.dn ((P.about ..).1.symm.trans b3)).trans (C.du _)))).1.mem_iff.1 z
  step := by
    rintro w ⟨own, grp, born, upto, s0, ln, armed, last, got, ok, began, heard, gots, once, shown, gets, fair, passes, beat, on, file⟩ d σ top φ κ n m c c' u0 co x B gn s t b y cx v g us uy uc hr ⟨h, e, nm, q, hd, a, u, kv, tr, sh, p⟩ l l' po g' cc cb du _ kn bt aw inp
    cases (show s0 = ⟨d.g, h⟩ from e); have xo := xok C P Y d rfl B gn us tr inp; have bt : 1000 * u0 ≤ h.s.seen := bt; have Sl := shl C P Y H d
    have sy : y.1.2.s.seen ≤ 1000 * t ∧ ((h.s.z.kv.map (·.1)).isSome → y.1.2.s.z.kv.map (·.1) = h.s.z.kv.map (·.1)) := have r := (syncS H X st).step co x cx v us hr; ⟨r.1.seen, r.2.2.1⟩
    obtain ⟨k, ck, kk, -⟩ := tr.arm
    have tp {h : Host L d.g} {c a} (l : LitZ L d.g h.s.z c) (uc : U.ch c) (ua : U.ch a) (kv : ∀ k ∈ h.s.core, k.v = vw L S d.g d.k a) : c = a := by
      obtain ⟨_, m, vi, -⟩ := l; obtain ⟨j, cj, rfl⟩ := Option.map_eq_some_iff.1 m; exact cx.uq _ _ uc ua (by rw [← vi.tip H, kv j cj, vw_tip C, C.ud])
    have mc' := cx.sfx _ cx.best _ cb; have mc := cx.sfx _ mc' _ cc; cases tp l (cx.ch _ mc) u.1 kv; have u' := du _ cb (Nat.le_trans u.2.2.2.1.1 cc.length_le); have ub := du _ suffix_rfl (Nat.le_trans u'.2.2.2.1.1 cb.length_le)
    generalize hz : Host.step { h with out := [] } (1000 * t) (L.dn co) x = z; have ez : y = (⟨d.g, z⟩, z.out) := hz ▸ rfl; clear_value y; subst ez; dsimp only at sy ⊢
    have kz : ∀ j ∈ z.s.core, j.k = d.k ∧ j.v = vw L S d.g d.k c' := fun j m => by
      have : j.k = d.k := by have := sy.2 (by simp [State.z, show h.s.core = some k from ck]); simpa [State.z, show h.s.core = some k from ck, show z.s.core = some j from m, show k.k = d.k from kk] using this
      exact ⟨this, this ▸ (po.2 j m).1⟩
    have kh : ∀ j ∈ h.s.core, j.k = d.k ∧ j.v = vw L S d.g d.k c := fun j m => ⟨by cases ck.symm.trans m; exact kk, kv j m⟩
    have aw : h.s.seen ≤ 1000 * t ∧ 1000 * t ≤ h.s.seen + E.gap := ⟨v.seen, by rw [Y.par.2.2.2]; omega⟩; have rd : Rids (win C P Y d) h.s := fun y m => ⟨_, h, us, y, m, rfl⟩
    have S0 {b : Host L d.g} (e : b.e = h.e) (s : b.s = h.s) : StAwake (win C P Y d) (L.dn co) (vw L S d.g d.k c) t b q hd φ := ⟨s ▸ tr, (am_of C P Y H d cx.ch cx.uq u uc l g kh e s).1, s ▸ aw, by rw [s, (vw_ok c).2.1]; exact p.imp_right (· t (Nat.le_refl _))⟩
    have at' := (am_of C P Y H d cx.ch cx.uq u uc l g kh rfl rfl).2; have az := am_of C P Y H d cx.ch cx.uq u' uc l' g' kz rfl rfl
    have D := host_all Sl st hz (S0 rfl rfl) rd ck (kv k ck ▸ (vw_ok c).1) (sh.up (vw_ext cc) ⟨_, u', rfl⟩ (fun _ => id) (Nat.le_refl _)) xo ⟨_, X.tick _ at'⟩ (by
      rintro _ hs _ ms rfl; obtain ⟨c2, -, o, -⟩ := X.msg (1000 * t) cx mc ⟨_, h, us, rfl⟩ at' hr.1 hr.2
      exact o.imp (·.1) fun ⟨lt, _, c3, o1, o⟩ => have o := feeds_rng o; ⟨fun z => by have := o1.length_le; rw [o.2 z] at this; omega, _, o.1⟩) (fun e => by rw [cx.uq _ _ u'.1 u.1 (X.fn az.2 (e ▸ at'))]) (let ⟨_, _, _, _, y⟩ := l'; y) az.1
    have ok : z.s.ok ≤ t := by have : 1000 * z.s.ok ≤ z.s.seen := po.1; omega
    rw [show L.prog.about (d.g.grp, .press d.r (E.req d.o d.k d.p d.rd d.d)) = L.up (E.txid d.p) from (P.about ..).1]; rw [Done, (vw_ok c').2.1] at D
    rcases D with ⟨e, q, hd, ψ, a1, a2, a3, a4, a5, a6⟩ | ⟨f, q, e, a1, a2, a3⟩
    · exact .inr ⟨e, ψ, ⟨z, rfl, nm, q, hd, c', u', fun j m => (kz j m).2, a1, a2, a4.imp_right fun o _ => o.up ok⟩, a3 N Y.par.1, by rintro ⟨_, _⟩ e ⟨_, ⟨⟩, y⟩; exact a5 _ _ _ e (y _),
        fun e o => a6 e fun f => by obtain ⟨_, i⟩ := (on_iff (E := L.env d.g) (c := ⟨1000 * t, 0, E.gen, L.ora h.e [] [] []⟩)).1 (by simpa using o.2); cases (f _ rfl).symm.trans i⟩
    have : L.form f ∈ sd (L.up (E.txid d.p)) z := by rw [e]; exact mem_append_right _ mem_cons_self
    obtain ⟨o, m, r⟩ := mem_filterMap.1 this; split at r <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at r
    obtain ⟨g1, g2, g3, g4, g5⟩ := gd_ok C P Y d nm a1 u' ub cb (by simpa [syncS] using kn) ⟨_, _, z, uy, r.2 ▸ m⟩
    exact .inl ⟨_, .wait _ _, e, g1, by omega, nofun, nofun, by rw [g2, Nat.max_eq_right g4]; exact ⟨z, rfl, nm, q, none, c', u', fun j m => (kz j m).2, a2, a3, .inl (by rintro _ _ ⟨⟩; omega)⟩, g2 ▸ g5⟩
  one B _ a b := B.one _ _ _ _ _ _ (Debt.act _) a b
  sole B := B.sole _ _ _ _
  mute co _ _ := have := act_mute (co := L.dn co) rfl; ⟨fun _ ⟨_, _, _, _, m⟩ => (this _ m).1 _ _ _ _ _ rfl, fun _ _ m => (this _ m).2 _ _ rfl⟩
  old co x m i r B a b c d e f _ g h _ := B.old _ _ co x m i r a b c d e f g h
  opn := by
    rintro w ⟨own, grp, born, upto, ⟨g, h⟩, ln, armed, last, got, ok, began, heard, gots, once, shown, gets, fair, passes, beat, on, file⟩ i a lg v ag hd κ n r en co B gn s t b y cx vz gz us uy uc rq wa ua hh l on po ti ak ca e1 e2 ⟨fi, -⟩
    obtain ⟨g1, ow, K⟩ := B.key gn; have pre := B.post b cx.best l; obtain ⟨_, m, vi, -⟩ := l; obtain ⟨k, ck, rfl⟩ := Option.map_eq_some_iff.1 m; have K := K k ck; have kv := (pre.2 k ck).1
    generalize hz : Host.step { h with out := [] } (1000 * t) (L.dn co) (.act i (.pay a false lg v) ag hd) = z; have ez : y = (⟨g, z⟩, z.out) := hz ▸ rfl; clear_value y; subst ez; have ck : h.s.core = some k := ck; dsimp only at ak ⊢
    cases la : L.act k.k i a false lg v.isSome; (simp only [Host.step, ck, la, Option.bind_some] at hz; subst hz; cases mem_singleton.1 ak); rename_i x0; have ia := (P.aid (.act la)).1
    have pl : ∀ q ∈ h.s.pend, q.aid = L.aid i → ∃ x g a' ch ins pl co, Is L k.k i a false lg v.isSome x ∧ (L.fn g).build a' k.k ch x ins pl co = some q.plan := fun q m e => by
      obtain ⟨j, _, _, _, _, p1, p2, p3, p4⟩ := (K.file q m).2.2.1; cases (C.aid p2).symm.trans ((congrArg L.unaid (p3.symm.trans e)).trans (C.aid ua)); cases wa.symm.trans p1; exact p4
    obtain ⟨u, x, x1, id, xy, ⟨k', l, q, o, ⟨P0, _, pk⟩, bd, qq, nw, fl, ol, n1, n2, n3, n4, du, out⟩, ⟨bt, zs⟩, j, rr, _, rfl, pm⟩ := act_new (h := { h with out := [] }) (co := L.dn co) (ag := ag) rfl on.1 ck la ia (fun p => (Y.word p _).trans ia)
      (filter_eq_nil_iff.2 fun y m => by rw [(K.card y m).1]; rcases hh with u | u <;> simp [u])
      (fun q m e y f _ => have f := file_mem f; let ⟨_, _, _, _, _, _, _, p, b⟩ := pl y f.1 (((K.file q m).2.2.2.2 y f.1 f.2).trans e); Y.pool _ p b)
      (fun q m _ _ _ _ _ e => by subst e; have := (K.file q m).2.2.2.1; change (w.first (L.about _)).isNone = true at fi; rw [(P.about ..).1] at fi; simp_all) (hz ▸ ak)
    rw [hz] at zs; cases ck.symm.trans (id.2.2.1.symm.trans (on_core' o)); obtain ⟨rfl, cd, rd, cm, ca', rfl⟩ := (out _ pm).2.2 _ _ _ _ rfl; rw [show u.cards = h.s.cards from id.2.2.2.1] at cm n3; rw [show u.pend = h.s.pend from id.1] at nw ol
    have is : Is L k.k i a false lg v.isSome x1 := xy.elim (· ▸ .act la) fun ⟨p, m, e, z⟩ => let ⟨_, _, _, _, _, _, _, p, b⟩ := pl p m e; z ▸ .same p (.act la) b
    have qm : q ∈ z.s.pend := zs ▸ (mem_filter.1 (fl ▸ mem_cons_self)).1; have zc : z.s.core = some (k.act ((L.env g).sys.rid q)) := by rw [zs]; exact n2
    have ln := vi.2.2; have ub := cx.ch _ cx.best
    let d : Debt L S U G Y.calm Y.tk := ⟨g, i, en, a, lg, v, k.k, q.rid, q.plan, cd, b, L.ora h.e [] [] [], rd, x1, B.short _ _ _ _ ti wa, g1, K.host, fun y m => by
      rw [K.ks] at m; cases (show grp = none from gn); simp only [HushGames.Host.accs, HushGames.Host.g, Option.bind_none, Option.elim_none, HushGames.ones, mem_map, mem_flatMap, Option.mem_toList, mem_range] at m
      obtain ⟨_, ⟨sd, a, j, b, rfl⟩, rfl⟩ := m; exact ⟨sd, mem_of_getElem? a, j, b, rfl⟩, ua, is, ub, ⟨_, _, _, _, kv ▸ bd, by
      simp only [St.pick, Option.ite_none_right_eq_some, Option.some.injEq] at pk; obtain ⟨-, rfl⟩ := pk; have sb (e m) := mem_filter.1 (pick_sub k.v P0 (askOf (E := L.env g) ⟨1000 * t, 1000 * t, L.dn co, L.ora h.e [] [] []⟩ u k x1) e m)
      have hd : (k.v.pick P0 (askOf (E := L.env g) ⟨1000 * t, 1000 * t, L.dn co, L.ora h.e [] [] []⟩ u k x1)).2 ⊆ (vw L S g k.k b).held := fun e m => kv ▸ (by have := (sb e m).1; split at this <;> exact (mem_filter.1 this).1)
      exact ⟨fun n m => by obtain ⟨e, m', rfl⟩ := mem_map.1 m; exact ⟨e, hd m', rfl, by have := (sb e m').2; simp only [askOf, Bool.and_eq_true, ln] at this; exact this.1⟩,
        _, hd, rfl, fun l e z => by have := pick_fits _ _ _ l e z; simp only [askOf, Bool.and_eq_true, ln] at this; exact this.1⟩⟩, K.crd,
      ⟨g, z, uy, ⟨_, zc, rfl⟩, ⟨q, qm, rfl⟩, _, _, _, _, _, _, _, bd⟩, (po.2 _ zc).2 q qm, ⟨g, z, uy, q, qm, rfl⟩, ca, e1, tt _ ti⟩
    have D : d.Due b := ⟨ub, suffix_rfl, K.born b cx.best, ⟨Nat.le_refl _, e2⟩, rfl, fun y e => by rw [← kv, ← du]; cases y; cases e; rfl⟩
    have hl : ∀ y ∈ z.s.held, y ∈ h.s.held := by rw [zs]; exact fun y m => id.2.1 ▸ n1 ▸ m
    refine ⟨d, _, rfl, rfl, rfl, rfl, rfl, D, fun u l => hz ▸ (seen_step (Nat.mul_le_mul_left _ l)).1 (Nat.le_trans (Nat.mul_le_mul_left _ l) (Nat.le_of_eq on.1.symm)), ⟨z, rfl, fun y u => by simpa [sigOk] using .inr u, q, none, b, D, fun j m => by cases zc.symm.trans m; exact kv, ⟨zs ▸ fl, filter_eq_nil_iff.2 fun y m e => ?_, ⟨qq.1.trans (P.aid is).1, rfl, qq.2.2.2⟩,
      fun y m e => ?_, fun y m => ?_, ⟨_, zc, rfl, by rw [(act_eq ..).2.2.2]; erw [lookup_cons_self]; simp [win, d, ln]⟩, ?_⟩, .ask ⟨b, D, rfl⟩ (.inl ⟨rfl, qq.2.2.1⟩) qq.2.1 (congrArg (·.2.1) qq.2.2.1), .inl nofun⟩, fun co' uc' => ?_⟩
    · obtain ⟨-, -, p, m, e', -⟩ := K.held y (hl y m); exact (nw p m).1 (e'.trans (of_decide_eq_true e))
    · obtain ⟨p, m, e'⟩ := (ol y (by rw [zs] at m; exact m)).resolve_left fun z => e (z ▸ rfl); exact e' ▸ (nw p m).2
    · obtain ⟨a1, a2, p, m, -, _, _, _, _, _, a3⟩ := K.held y (hl y m); exact ⟨a1, a2, fun _ w i t => (nw p m).2 ((win C P Y d).oth a3 i t)⟩
    · rw [zs]; erw [n3]; cases f : find? _ h.s.cards; exact absurd (by simpa [win, d] using ca') (find?_eq_none.1 f _ cm)
      exact congrArg some ((K.card _ cm).2.2.1 _ (mem_of_find?_eq_some f) (by have := find?_some f; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2.trans ca'.symm))
    have sd := getElem?_eq_getElem ow; obtain ⟨pg, yy, sg, sc, d1, d2, d3, d4⟩ := Y.dev d co' sd (K.card _ cm).2.1 ca'; obtain ⟨t1, t2⟩ := (K.card _ cm).2.2.2 _ _ _ _ _ _ _ _ _ sd rq uc' d1 d2
    obtain ⟨sc, rfl, ft, -⟩ := P.fits ua is bd d.plan (K.card _ cm).2.1 ca' t2; obtain ⟨j, jl, lb, av⟩ := d4 _ _ rfl t2; have src : sc.src = a.src := by simp only [HushGames.Pay.fits, Bool.and_eq_true, beq_iff_eq] at ft; exact ft.1.1.1.1.1
    refine ⟨sc, _, t1, src ▸ ft, ⟨_, lb, ?_⟩, ⟨_, rfl, d3⟩, av ▸ B.own _ j sd jl⟩
    simp only [named, ite_true, HushGames.ones, sd, Option.toList_some, flatMap_singleton, any_eq_true]; exact ⟨((N.one G.seeds[own] j, [own], 1), j), mem_zipIdx_iff_getElem?.2 (by simp [jl]), by simp [← src, ← av]⟩
end LedgerRules.ConsentProgram.PressSources
#print axioms LedgerRules.ConsentProgram.PressSources.oweS
