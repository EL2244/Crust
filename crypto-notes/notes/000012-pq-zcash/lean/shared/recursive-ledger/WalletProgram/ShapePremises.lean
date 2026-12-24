import WalletProgram.ShapeClause
import WalletProgram.OnceGame
/-! The premises of twins and shapes, from the invariants of the other games. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net WInv HE Play LawN)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (Φ : LawF E)
structure LawY where
  un : Chain N → N.Blk → Nat
  (units : ∀ g c b, g.born ≤ c.length → E.units (S.blk g c b) = un c b) (thin : ∀ k l b, E.units (E.thin k l b) = E.units b)
  late : ∀ {g k c}, U.host g k → U.ch c → Born S g k c → (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).held ≠ [] → g.born ≤ c.length
  same : ∀ {k k' p p'}, U.plan k p → U.plan k' p' → E.txid p = E.txid p' → (Φ.rigid p ↔ Φ.rigid p') ∧ (E.ins p).Perm (E.ins p') ∧ E.till p = E.till p' ∧ E.lives p = E.lives p'
  name : ∀ {g a k ch x i pl co g' a' k' ch' x' i' pl' co' p p'}, U.plan k p → U.plan k' p' → E.txid p = E.txid p' → ¬Φ.rigid p →
    (L.fn g).build a k ch x i pl co = some p → (L.fn g').build a' k' ch' x' i' pl' co' = some p' → E.aid x = E.aid x'
  lane : ∀ {k i y ln lg v x g a ch ins pl co p}, Is L k i y ln lg v x → (L.fn g).build a k ch x ins pl co = some p → Φ.rigid p → ln = true
  pub : ∀ {p fee an w}, Φ.rigid p → Pv (L := L) p fee an w → N.pub (N.tx (L.form w)) = 0
variable {S U Φ} {G : HushGames.Env N} (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (Y : LawY S U Φ) (B : LawB L) (Z : LawZ L Φ) {w : World L.prog}
def us : Chain N → List Nat | [] => [] | b :: c => Y.un c b :: us c
def tau (w : World L.prog) (t : N.I) : Array E.I × List Nat := let c := (w.chain t).getD []; ((c.reverse.map (L.dn <| N.id ·)).toArray, us Y c)
theorem ch_ids {g} : ∀ c, (chOf L S g c).map (·.1.id) = c.map (L.dn <| N.id ·) | [] => rfl | _ :: c => congrArg _ (ch_ids c)
theorem ch_us {g m} (h : g.born ≤ m) : ∀ c, ((chOf L S g c).map (E.units ·.2)).take (c.length - m) = (us Y c).take (c.length - m)
  | [] => rfl | b :: c => by
    by_cases l : m ≤ c.length; rotate_left; rw [show (b :: c).length - m = 0 by simp; omega]; rfl
    rw [length_cons, Nat.succ_sub l]; exact (congr (congrArg cons (Y.units g c b (Nat.le_trans h l))) (ch_us h c) :)
include Y in
theorem kept_us {g k} (c) : (keptOf L S g k c).map (E.units ·.2) = (chOf L S g c).map (E.units ·.2) := by
  unfold keptOf; split; rotate_left; rfl
  induction chOf L S g c with | nil => rfl | cons a l i => exact cons_eq_cons.2 ⟨Y.thin .., i⟩
include Λ
theorem kept_cfg {a b u m u' m' k} (c) : keptOf L S ⟨a, b, u, m⟩ k c = keptOf L S ⟨a, b, u', m'⟩ k c := by
  have : chOf L S ⟨a, b, u, m⟩ c = chOf L S ⟨a, b, u', m'⟩ c := by induction c with | nil => rfl | cons x c i => simp only [chOf, i, Λ.X.blk ⟨a, b, u, m⟩, Λ.X.blk ⟨a, b, u', m'⟩]
  unfold keptOf; rw [this]
theorem still_void {g g' : Cfg N} {k b d} {y q : E.Q} (gb : (g.grp, g.born) = (g'.grp, g'.born)) (sx : b <:+ d) (e : E.txid y.plan = E.txid q.plan ∧ (E.ins y.plan).Perm (E.ins q.plan) ∧ E.till y.plan = E.till q.plan ∧ E.lives y.plan = E.lives q.plan)
    (vd : (viewOf (S := (L.env g).sys) k (keptOf L S g k b)).void y = true) : (viewOf (S := (L.env g').sys) k (keptOf L S g' k d)).void q = true := by
  obtain ⟨s, rfl⟩ := sx; rw [← drop_left (l₁ := s) (l₂ := b), ← kept_drop] at vd; have := void_up (Λ.P.lives _) vd (take s.length (keptOf L S g k (s ++ b))); rw [take_append_drop] at this
  obtain ⟨_, _, _, _⟩ := g; obtain ⟨_, _, u, m⟩ := g'; cases gb; rw [kept_cfg Λ (u' := u) (m' := m)] at this; simp only [View.void, e.1, e.2.1.contains_eq, e.2.2.1, e.2.2.2] at this ⊢; exact this
include Sg
theorem one_of (f : G.wf = true) (p : Play U G w) (o) : One (HushGames.Clean w o) := by
  have r := Plug.rest (p := keysP Λ) Λ f p; have wi := p.winv f
  rintro _ ⟨h, m, e, rfl⟩ k u; obtain ⟨_, j, -⟩ := r.hosts h (.inl m); have kv := kv_mem u; obtain ⟨c, c1, c2, -⟩ := (j.m.key _ kv).2.1
  refine ⟨by have := congrArg View.tag (j.m.view Λ wi kv c1 c2).1; rw [viewOf_eq] at this; exact this, ?_⟩
  rintro _ ⟨t, m', e', rfl⟩ k' u'; obtain ⟨_, j', -⟩ := r.hosts t (.inl m'); have kv' := kv_mem u'; have e := e.trans e'.symm; simp only [Prod.mk.injEq] at e
  refine Λ.C.kid (j.m.key _ kv).1 (j'.m.key _ kv').1 (Sg.ksi (j.m.key _ kv).1 (j'.m.key _ kv').1 (j.m.crd wi j.own kv) (j'.m.crd wi j'.own kv') ((j.m.keys Λ wi j.own kv).1.trans (.trans ?_ (j'.m.keys Λ wi j'.own kv').1.symm)))
  simp only [HE.accs, HE.g, HushGames.Host.e, e.1, e.2.2]
include B in
theorem twins_game (f : G.wf = true) (p : Play U G w) : HushGames.Twins w ∧ ∀ h ∈ w.hosts, h.began = true → ∀ co x, HushGames.loud h.st x (L.prog.step h.st w.now co x) = false := servers B (HushGames.play_tw p) (one_of Λ Sg f p)
include O Nm
theorem pm_of (f : G.wf = true) (n : HushGames.Fin U G w) : Pm Φ (tau Y w) (HushGames.Snap w) (w.acts[·]? = some ·) fun i x => (true, i, x) ∈ w.rk := by
  have r := Plug.rest (p := plugO (A := False) Λ Sg O Nm (keysP Λ) nofun) Λ f n.play; have wi := n.play.winv f; have ua := n.ins.act
  have file {h} (m : h ∈ w.snaps) {p} (u : p ∈ h.st.2.ef) : ∃ k, U.plan k p.2.2 ∧ Blt S U w k p ∧ Old w h.e p := by
    obtain ⟨_, j, -, kl, ko⟩ := r.hosts h (.inl m); unfold Host.ef at u; cases o : h.st.2.s.core <;> rw [o] at u
    · obtain ⟨y, y1, u⟩ := mem_flatMap.1 u; obtain ⟨q, q1, rfl⟩ := mem_map.1 u; exact ⟨_, (kl.2.fs y y1 q q1).2.1, ((j.m.fs y y1).fine q q1).1, ko.fs (kv_none.2 o) y y1 q q1⟩
    · exact ⟨_, ((kl.asked.pl _ (kv_mem o)).1 p u).2.1, j.m.blt (kv_mem o) u, (ko.pl _ (kv_mem o) p u).resolve_right fun z => by simpa using z.1⟩
  have askd {i x} (a : (true, i, x) ∈ w.rk) : ∃ k, ∃ p : Id E, tx (L := L) p = x ∧ L.unaid p.2.1 = i ∧ U.plan k p.2.2 ∧ Blt S U w k p := by
    obtain ⟨y, m, e⟩ := mem_map.1 a; obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; simp only [Prod.mk.injEq] at e; obtain ⟨-, g, k, a, rd, d, p, h1, h2, h3, -⟩ := r.gl.2.ur j y m e.1
    exact ⟨k, p, by rw [← e.2.2, show y.q = _ from h1]; exact (Λ.P.about ..).1.symm, h2.symm.trans e.2.1, h3.2.1, h3.2.2.2.1⟩
  have kn {h} (m : h ∈ w.snaps) {y} (u : y ∈ h.ln.know) : (true, y.1, y.2) ∈ w.rk := by
    obtain ⟨_, -, -, kl, -⟩ := r.hosts h (.inl m); have : w.asked y.1 y.2 = true := by
      cases o : h.st.2.s.core; exact (kl.2.old (kv_none.2 o)).elim (fun e => nomatch (show h.ln.know = [] from e) ▸ u) fun ⟨_, _, _, z⟩ => (z y u).1; exact ((kl.2.pl _ (kv_mem o)).2 y u).1
    simp only [World.asked, any_eq_true, Bool.and_eq_true, beq_iff_eq] at this; obtain ⟨t, a, ⟨b, c⟩, d⟩ := this; exact mem_map.2 ⟨t, a, by rw [b, c, d]⟩
  have act {k k' p p'} (a : Blt S U w k p) (b : Blt S U w k' p') (c : U.plan k p.2.2) (d : U.plan k' p'.2.2) (e : E.txid p.2.2 = E.txid p'.2.2) (nr : ¬Φ.rigid p.2.2) : p.2.1 = p'.2.1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, a1, a2, a3, -⟩ := a; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, b1, b2, b3, -⟩ := b; rw [a3, b3, ← (Λ.P.aid a1).1, ← (Λ.P.aid b1).1]; exact Y.name c d e nr a2 b2
  have own {h} (m : h ∈ w.snaps) {p} (u : p ∈ h.st.2.ef) (nr : ¬Φ.rigid p.2.2) {i} (a : (true, i, tx (L := L) p) ∈ w.rk) : p.2.1 = L.aid i ∧ L.unaid p.2.1 = i := by
    obtain ⟨_, a1, a2, -⟩ := file m u; obtain ⟨_, q, b0, rfl, b1, b2⟩ := askd a; rw [act a2 b2 a1 b1 (up_inj Λ b0).symm nr]; exact ⟨(b2.act Λ ua).1.symm, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a b e => ?_⟩
  · rintro _ _ ⟨h, m, -, rfl, -⟩ k u; obtain ⟨_, j, -⟩ := r.hosts h (.inl m); have kv := kv_mem u; obtain ⟨c, c1, c2, -⟩ := (j.m.key _ kv).2.1; obtain ⟨v1, -, v3⟩ := j.m.view Λ wi kv c1 c2
    have t : tau Y w (L.up k.v.tip) = ((c.reverse.map (L.dn <| N.id ·)).toArray, us Y c) := by unfold tau; erw [← c2, HushGames.chain_eq Λ.uq wi.ch c1]; rfl
    have l : k.v.chain.length = (tau Y w (L.up k.v.tip)).1.size := by rw [t]; simpa using v3
    refine ⟨l, fun z => ⟨?_, l, Nat.le_trans (Y.late (j.m.key _ kv).1 (wi.ch c c1) (born_ok Λ wi r.ci (.refl w) n ⟨h, m, rfl, rfl, rfl⟩ j.own j.m kv c c1) (v1 ▸ z)) (Nat.le_of_eq v3.symm), fun x y => ?_⟩⟩ <;> rw [t]
    · have := congrArg View.ids v1; rw [viewOf_eq] at this; refine this.trans (congrArg List.toArray ?_); rw [map_reverse, map_reverse, ← ch_ids (S := S) (g := h.st.1)]
      have := congrArg (map (·.id)) (kept_len (E := L.env h.st.1) k.k (chOf L S h.st.1 c)); rw [map_map, map_map] at this; exact congrArg _ this
    · have := congrArg View.chain v1; rw [viewOf_eq] at this; simp only [vw]; erw [v3, this, map_map, kept_us Y]; exact ch_us Y y c
  · rintro _ _ ⟨h, m, x, rfl, rfl⟩ p u; obtain ⟨_, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, b, -⟩, o⟩ := file m u
    exact ⟨⟨_, o.2 x⟩, fun e => (Λ.P.ins b).2 (map_eq_nil_iff.1 (e ▸ (Λ.P.ins b).1).symm.eq_nil)⟩
  · rintro _ _ _ _ ⟨h, m, -, rfl, -⟩ ⟨t, m', -, -, rfl⟩ p u nr i j a b; exact (own m u nr (kn m' a)).2.symm.trans (own m u nr (kn m' b)).2
  · rintro _ _ _ _ ⟨h, m, -, rfl, rfl⟩ ⟨t, m', -, rfl, -⟩ p u nr k o ⟨fs, ⟨q, rfl, du⟩, ne⟩ i a; obtain ⟨_, j, -, kl, -⟩ := r.hosts h (.inl m); have kv := kv_mem o
    obtain ⟨y, y1, -, y2⟩ | ⟨c, c1, c2, ⟨g, y, -, gb, y1, y2, vd⟩, -⟩ := ((kl.2.pl _ kv).2 _ a).2; exact ne y (ef_warm (congrArg _ o) ▸ y1) (up_inj Λ y2)
    obtain ⟨_, a1, -⟩ := file m' u; have e := And.intro (up_inj Λ y2) (Y.same y1 a1 (up_inj Λ y2)).2; obtain ⟨d, d1, d2, -⟩ := (j.m.key _ kv).2.1; obtain ⟨v1, v2, -⟩ := j.m.view Λ wi kv d1 d2
    have := (congrArg (·.void q) v1).trans (still_void Λ gb (r.ci.under c1 d1 (v2 ▸ ((j.m.top _ kv).2.2 fs.1 fs.2) ▸ c2)) e vd)
    simp only [View.due, Bool.and_eq_true, Bool.not_eq_true'] at du; cases du.2.symm.trans this
  · rintro _ _ i y ln _ _ _ _ _ ⟨h, m, -, rfl, -⟩ p u a ac pv z
    have nr : ¬Φ.rigid p.2.2 := fun rg => by
      obtain ⟨_, a1, -⟩ := file m u; obtain ⟨_, q, b0, rfl, b1, j, _, _, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, -⟩ := askd a; rw [c4, Λ.C.aid (ua _ _ c1)] at ac; cases ac.symm.trans c1
      simp [Y.pub rg pv, Y.lane c2 c3 ((Y.same a1 b1 (up_inj Λ b0).symm).1.1 rg)] at z
    exact ⟨nr, (own m u nr a).1⟩
  · have := congrArg L.unaid e; rw [Λ.C.aid (ua _ _ a), Λ.C.aid (ua _ _ b)] at this; cases this; exact Option.some.inj (a.symm.trans b)
include Y B Z in
/-- The shape clause, from laws alone -/
theorem shape_game (f : G.wf = true) (n : HushGames.Fin U G w) : HushGames.Shape w := shapes B Z (HushGames.play_lw n.play) («show» Λ Sg f n.play) (pm_of Λ Sg O Nm Y f n)
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.twins_game
#print axioms LedgerRules.ConsentProgram.shape_game
