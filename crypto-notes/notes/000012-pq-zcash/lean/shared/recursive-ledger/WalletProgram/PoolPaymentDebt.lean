import WalletProgram.DebtPass
/-! Liveness of pool payments: the debt of a pool payment on a single account. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {O : Owe E Y} {κ : Nat × Option Nat × Nat → Y.K} {w v z : World P} {h g : Host P} {a b : Arm N} {d : O.T} {i p k n m : Nat} {bk : Bool} {co : N.I} {x : In N P.Msg P.Req P.Rep}
attribute [local irreducible] close feed emit answer pass
abbrev J0 (O : Owe E Y) (w : World P) := Jw O w fun _ => X0
theorem xs0 (i) : (fun _ => X0 : Nat → Xs P) = XS i X0 := by funext j; simp [XS]
theorem Tr.x0 {t t' φ ψ c c' s s'} (r : Tr O w x h g d t t' φ ψ c c') (y : X0 (P := P) s t k bk φ c) : X0 (P := P) s' t' k bk ψ c' := fun j e => y j ((r.ask j e).1.trans e)
theorem Jw.pass {slow} (G : Gl O κ z) (c : U.word co) (J : J0 O w) (I : Ih E Y κ w) (m : Mid U E z w) (l : Le (pass E w i h slow co) z) (a : w.hosts[i]? = some h) : J0 O (pass E w i h slow co) := by
  obtain ⟨n0, r, I0⟩ := I.beg G.f G.q G.kf m a; have ⟨f, q, kf, _⟩ := G; unfold J0 at J ⊢; rw [xs0 i] at J ⊢
  let p := (Y.key h.st).isSome ∧ (∃ y ∈ h.gets, Y.Cur h.st y) ∧ w.best.length ≤ n0 + N.life
  let Q (l) (S) (v : World P) := (v.best, v.now) = (w.best, w.now) ∧ Iw E Y κ v (Xi Y w.best i (S1 Y w.best h n0 l)) ∧ Jw O v (XS i S)
  let A : Xs P := fun s t k bk φ c => XG h.on p w.now w.best.length s t ∧ X0 s t k bk φ c; let B (l : List Nat) : Xs P := XB h.on p w.now w.best fun j bk => bk = false ∧ j ∈ l
  let D : Xs P := fun s t k bk φ c => B [] s t k bk φ c ∧ Y.On s.1 w.now
  have nt {v y l} (m : Mid U E z v) (m' : Mid U E z (pNet E i co v y)) (x : Q l A v) : Jw O (pNet E i co v y) (XS i A) := by
    obtain ⟨e, t⟩ := Prod.mk.inj x.1; unfold pNet at m' ⊢; split; rotate_left; exact x.2.2
    rw [if_pos ‹_›] at m'; exact x.2.2.feedi G x.2.1 m m' c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u o => ⟨e ▸ t ▸ u.xg (e ▸ t ▸ o.1), u.x0 o.2⟩) (fun _ _ _ _ _ _ o => t ▸ o.1.2.1.2) (fun _ _ _ _ e => by cases e; assumption) fun _ _ => ‹_›
  have fi {v x S} (m : Mid U E z v) (m' : Mid U E z (LedgerRules.HushGames.feed E i co v x)) (y : Q [] S v) (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk v hs pf = true) : Iw E Y κ (LedgerRules.HushGames.feed E i co v x) (Xi Y w.best i (S1 Y w.best h n0 [])) :=
    y.2.1.feedi f q kf m m'.le (fun _ _ _ _ d _ _ _ s o => by rw [← (Prod.mk.inj y.1).1] at o ⊢; exact o.fed d s nofun) hd
  have xb {v x g g' d k bk t t' φ ψ c c'} (e : (v.best, v.now) = (w.best, w.now)) (u : Tr O v x g g' d t t' φ ψ c c') (o : B [] g.xv t k bk φ c) : B [] g'.xv t' k bk ψ c' ∧ Y.Lit g.st v.best := by
    unfold B at o ⊢; rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2] at o ⊢; exact ⟨u.xb o fun _ => id, o.2.1 ▸ u.ch.2.2.1⟩
  refine pass_rule (Q0 := Q h.gets A) (Q1 := fun l => Q l A) (Q2 := fun l v => Q [] (B (l.map (·.2))) v ∧ (l.map (·.2)).Nodup ∧ ∀ y ∈ l, v.recs[y.2]? = some y.1) (Q3 := Q [] (B [])) (Q4 := Q [] D) (Q5 := Q [] D)
    (Q6 := Q [] fun s t k bk φ c => D s t k bk φ c ∧ O.Seen s.1 w.now ∧ ∀ u r, φ = .due u r → 1000 * w.now ≤ u) (Q7 := fun v => Jw O v (XS i X0)) c m l ⟨pBeg_bn, I0, ?_⟩
    (fun v m m' x => ⟨pNet_bn.trans x.1, ?_, nt m m' x⟩) (fun v r g m m' x => ⟨pNet_bn.trans x.1, ?_, nt m m' x⟩) (fun v m x => ⟨⟨x.1, x.2.1, ?_⟩, by simp [nodup_range'], fun y u => mem_zipIdx_iff_getElem?.1 u⟩) (fun v r y m m' ⟨x, nd, rc⟩ => ?_)
    (fun v m m' ⟨x, _⟩ => ⟨(feed_fm ..).bn.trans x.1, fi m m' x nofun, x.2.2.feedi G x.2.1 m m' c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u o => (xb x.1 u o).1) fun _ _ _ _ _ _ o => (Prod.mk.inj x.1).2 ▸ o.1.2.1.2⟩) (fun v m m' x => ⟨pOld_bn.trans x.1, ?_⟩)
    (fun v m m' x => ⟨(feed_fm ..).bn.trans x.1, fi m m' x nofun, x.2.2.feedi G x.2.1 m m' c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s u o => (xb x.1 u o.1).imp_right fun y => ?_) fun _ _ _ _ _ _ o => (Prod.mk.inj x.1).2 ▸ o.1.1.2.1.2⟩)
    (fun v m m' x => ⟨(feed_fm ..).bn.trans x.1, fi m m' x nofun, x.2.2.feedi G x.2.1 m m' c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s u o => ⟨(xb x.1 u o.1).imp_right fun y => ?_, ?_⟩) fun _ _ _ _ _ _ o => (Prod.mk.inj x.1).2 ▸ o.1.1.2.1.2⟩) fun v m x => ?_
  · have J1 : Jw O w (XS i fun s t k bk φ c => (s = h.xv ∧ p) ∧ X0 s t k bk φ c) := J.imp fun g b d _ _ _ c _ u e _ o l1 _ l2 s => by
      cases a.symm.trans u; have y := (Y.le (m.cx f q Y.wt) (I.hosts i h a).1.v _ _ (r e).1.g).2.2 c l1; have := o.num
      exact ⟨⟨rfl, y.1, ((r e).2.cu y.1).resolve_right fun t => by simpa [t.1] using o.hst.2.1, by omega⟩, s⟩
    unfold pBeg; refine Jw.ati (S := A) (F := fun _ => id) ?_ (fun _ => ⟨rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩⟩) fun _ _ _ _ _ _ _ _ _ ⟨a, b, c, d, e, f, g⟩ => .inr ⟨a, b, c, d, e, f, g⟩
    split; exact J1.imp fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s => ⟨s.1.1 ▸ ⟨rfl, ⟨s.1.2, Nat.le_trans ‹_› (Nat.add_le_add_left O.gap _)⟩, .inl ‹_›⟩, s.2⟩
    refine J1.ati (fun _ => ⟨rfl, rfl, fun b => ⟨rfl, by cases b.owe <;> simp [Option.filter_some, Nat.lt_or_ge]⟩⟩) fun g b d k bk _ _ t _ o => (Nat.lt_or_ge (g.beat + N.gap) w.now).imp (fun y => by simp [o.arm.2.1, Option.filter_some, y]) fun (y : w.now ≤ g.beat + N.gap) =>
      o.to (.refl _) rfl rfl t (by rw [o.arm.2.1, Option.filter_some, if_pos (by simpa using y), ← o.arm.2.1]) ⟨o.num.2.2.1, Nat.le_refl _⟩ ⟨fun _ t => t, rfl, rfl, Nat.zero_le _⟩ fun _ _ s => ⟨⟨congrArg (·.2.1) s.1.1, ⟨s.1.2, y⟩, .inr rfl⟩, s.2⟩
  all_goals obtain ⟨e, t⟩ := Prod.mk.inj x.1
  · have y := x.2.1; rw [← e] at y m' ⊢; exact y.net f q kf m m' (.inl ⟨rfl, rfl⟩)
  · have y := x.2.1; rw [← e] at y m' ⊢; exact y.net f q kf m m' (.inr ⟨g, rfl, rfl⟩)
  · refine x.2.2.imp fun g b d k bk φ c _ u ed y o l1 l2 _ s => ⟨s.1, ?_, fun j y' => .inr ⟨s.2 j y', let ⟨r, t, _⟩ := y.r0; mem_map.2 ⟨(r, k), mem_zipIdx_iff_getElem?.2 t, rfl⟩⟩⟩
    obtain ⟨bs, -, y⟩ := x.2.1.hosts i g u; obtain ⟨n, y1, y2⟩ := y ed; have cx := m.cx f q Y.wt; have le := Y.le cx bs.v _ _ y1.g; obtain ⟨k1, k2 | ⟨_, ⟨⟩, _⟩⟩ := (y2.1 rfl).2 s.1.2.1.1.1 s.1.2.1.1.2.1
    rw [← e]; by_cases b0 : v.best = []; rw [b0] at l2 ⊢; exact suffix_nil.1 l2
    have := s.1.2.1.1.2.2; rw [← e] at this k2; obtain ⟨c', c1, c2, c3⟩ := le.2.1 (by omega) b0 k1; cases cx.uq _ _ (cx.ch _ c1) (cx.ch _ (cx.sfx _ cx.best c l2)) ((Y.lit c3).1.symm.trans (Y.lit l1).1); exact l2.eq_of_length_le (by omega)
  · have y1 := x.2.1; have y2 := x.2.2; unfold B at y2; rw [← e] at y1; rw [← e, ← t] at y2; have nd := nodup_cons.1 nd; obtain ⟨y3, y4⟩ := y2.rep G y1 (Xi.wk S1.wk) c (rc y mem_cons_self) m m'
    exact ⟨⟨pRep_bn.trans x.1, e ▸ y1.rep f q kf c m m', by rwa [e, t] at y3⟩, nd.2, fun s u => y4 _ _ (fun j => nd.1 (mem_map.2 ⟨s, u, j⟩)) (rc s (mem_cons_of_mem _ u))⟩
  · unfold pOld at m' ⊢; split
    · rename_i j; refine ⟨x.2.1, x.2.2.imp fun g b d k bk φ c _ u ed _ o l1 _ _ s => ⟨s, ?_⟩⟩; obtain ⟨bs, -, y⟩ := x.2.1.hosts i g u; obtain ⟨n, y, -⟩ := y ed
      simp only [u, Option.any_some, Host.fresh, Bool.and_eq_true, Option.any_none, Bool.false_or, Option.any_eq_true, beq_iff_eq] at j; obtain ⟨⟨-, j, -⟩, sh, s1, s2⟩ := j
      rw [s.2.1, ← e] at l1; exact t ▸ (Y.lit l1).2 _ ((y.sh sh s1).2.1 s2) j (bs.cf.2.2 ▸ o.hst.2.2.2)
    · rw [if_neg ‹_›] at m'; exact ⟨fi m m' x nofun, x.2.2.feedi G x.2.1 m m' c (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s u o => (xb x.1 u o).imp_right fun y => t ▸ (s.top y).2.1 (.inr ⟨rfl, u.ch.2.2.2⟩)) fun _ _ _ _ _ _ o => t ▸ o.1.2.1.2⟩
  iterate 2 exact t ▸ (s.top y).2.1 (.inl (t ▸ o.2))
  · exact t ▸ ⟨u.sn rfl, u.tick rfl (t ▸ o.2)⟩
  refine x.2.2.ati (F := fun _ => id) (fun _ => ⟨by split <;> rfl, by split <;> simp, fun _ => ⟨rfl, .inr rfl⟩⟩) fun g b d k bk _ _ _ _ o => .inr ?_
  have x0 {s φ c} (y : B [] s b.t0 k bk φ c) (r) (u : φ = .ask r) : bk = false ∧ b.t0 = v.best.length := e ▸ (y.2.2 r u).resolve_right nofun
  split; exact o.imp fun _ _ _ _ _ s r u => (x0 s.1.1 r u).1
  obtain ⟨φ, c, p1, p2, p3, p4, p5, ⟨p6, p7⟩, p9, p8⟩ := o.ph; have cp := O.cap p1 p2; rw [← t] at p7 p8 p9; have cb : c = v.best := e ▸ p6.2.1; subst cb
  have tm : Tm v.best.length { g with passes := g.passes + 1, beat := v.now } b φ := by
    by_cases j : b.t0 = v.best.length; exact tm_top j cp.2.1 (Nat.le_refl _) (Nat.le_refl _) p8 (Nat.le_add_right ..)
    have nw : v.now ≤ g.beat + 7 := t ▸ p6.1.2.2.resolve_right (e ▸ j); refine ⟨Nat.le_trans ?_ (p5 nw).1, p8⟩; cases φ <;> simp only [cost]; exact absurd (x0 p6 _ rfl).2 j
    · rename_i n _; have := Nat.mul_le_mul_left N.pace (show 1 ≤ n - v.best.length from Nat.sub_pos_of_lt (Nat.lt_of_not_le fun y => cp.2.2 _ _ rfl y p7)); omega
    · have := p8 _ _ rfl; omega
  exact ⟨o.the, o.arm, o.hst, ⟨o.num.1, o.num.2.1, o.num.2.2.1, by have := (cost_new (N := N) (p := min (g.passes + 1) N.pace) (Nat.le_add_right v.now 7) (Nat.le_refl v.best.length) φ).2; have := tm.1; have := cp.1; dsimp only [id] at *; omega⟩,
    p9, o.due, φ, _, p1, p2, p3, p4, fun _ => tm, fun r u => (x0 p6 r u).1⟩
variable (U E) in
/-- plays whose moves pass C -/
inductive PlayOn (C : World P → Move P → Prop) : World P → Prop
  | nil : PlayOn C {}
  | cons {w : World P} {m : Move P} {v : World P} : PlayOn C w → C w m → step E w m = some v → U.Has w m v → PlayOn C v
theorem PlayOn.play {C} (p : PlayOn U E C w) : Play U E w := by induction p with | nil => exact .nil | cons _ _ t h i => exact i.cons t h
theorem step_mid {y} (p : Play U E w) (t : step E w y = some z) (h : U.Has w y z) : ∃ v a, move E w y = some v ∧ z = { v with alarm := a } ∧ Mid U E z w ∧ Mid U E z v := by
  have pv := p.cons t h; obtain ⟨u, x, rfl⟩ := Option.map_eq_some_iff.1 t; obtain ⟨x, bo⟩ := Option.filter_eq_some_iff.1 x; obtain ⟨a, b⟩ := prims_move ⟨h.co, h.blk⟩ p.who x
  have g : Fin U E _ := ⟨pv, ⟨h.gen, h.rq, h.act, h.st⟩, by rw [ring_def]; exact all_eq_true.1 bo⟩; rw [ring_def] at g ⊢
  have l (a) : Le u { u with alarm := a } := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩
  exact ⟨u, _, x, rfl, ⟨⟨w, p, .refl⟩, p.who, a.le.trans (l _), g⟩, ⟨w, p, a⟩, b, l _, g⟩
/-- an input outside a pass: within gap of the last counted pass, or after a sleep -/
def Near (tk : Nat → Prop) (w : World P) (i : Nat) : Prop := ∀ g ∈ w.hosts[i]?, (∃ a ∈ g.armed, tk a.id ∧ a.owe.isSome) → w.now ≤ g.last + N.gap → w.now ≤ g.beat + N.gap
/-- What a move must satisfy besides Near: an order for a tracked pool payment meets CleanL and makes the program ask (Opens), and the user drops only acts that exist. -/
def Good (E : Env N) (tk : Nat → Prop) (w : World P) : Move P → Prop
  | .act i a sure co => Near tk w i ∧ ∀ h x, w.hosts[i]? = some h → h.grp = none ∧ h.ln.edit = false → a.elim some (w.acts[·]?) = some x → let id := a.getRight?.getD w.acts.length
    let u := if a.isRight && sure then w else tell E { w with acts := w.acts ++ a.getLeft?.toList } id x
    tk id → Pool u id → CleanL u i id ∧ Opens E u h co (.act id x (a.isRight || !sure) (if N.fixed then h.on.filter (h.who E · |>.isSome) else []))
  | .drop i id _ => id < w.acts.length ∧ Near tk w i | .look i _ | .stale i _ | .tick i _ | .reply i .. | .forge i .. | .net i .. => Near tk w i | _ => True
theorem J0.put {s} (J : J0 O w) (l : i ≤ w.hosts.length) (e : ∀ b ∈ s.armed, b.owe = none) : J0 O (put w i s) := J.map put_le (Nat.le_refl _) fun j g a => by
  by_cases c : j = i; subst c; cases (put_at (E := E) l).1.symm.trans a; exact .inl e
  have rc (n : Nat) (t) (y : (LedgerRules.HushGames.put w i s).recs[n]? = some t) : ∃ r, w.recs[n]? = some r ∧ t = if r.h == i then { r with back := true } else r := by
    simp only [LedgerRules.HushGames.put, getElem?_map] at y; obtain ⟨r, y', rfl⟩ := Option.map_eq_some_iff.1 y; exact ⟨r, y', rfl⟩
  refine .inr ⟨g, id, put_inv l c ▸ a, rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩, fun b d k bk _ _ t y o => .inr ⟨bk, y.to put_le (fun r u q => by simp [LedgerRules.HushGames.put, u, q, c]) (fun n t u q => ?_) fun wd => ⟨wd.1, fun t u => ?_⟩,
    o.to put_le rfl rfl t rfl ⟨Nat.le_refl _, o.num.2.2.1⟩ ⟨fun _ t => t, rfl, rfl, Nat.le_refl _⟩ fun _ _ t => t⟩⟩
  · obtain ⟨r, u', rfl⟩ := rc n t u; split at q; cases q.2.2.1; exact ⟨r, u', q⟩
  · obtain ⟨n, u⟩ := mem_iff_getElem?.1 u; obtain ⟨r, u', rfl⟩ := rc n t u; split <;> exact wd.2 r (mem_of_getElem? u')
theorem J0.feed (G : Gl O κ z) (J : J0 O w) (I : Ih E Y κ w) (m0 : Mid U E z w) (m1 : Mid U E z (feed E i co w x)) (c : U.word co) (nr : Near O.tk w i) (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk w hs pf = true := by exact fun _ _ _ _ e => by cases e) (pre : ∀ g ∈ w.hosts[i]?, Pre E w g x := by exact fun _ _ => trivial)
    (ip : ∀ h d k bk, Dr O w i h d k bk → x ≠ .drop (O.id d) → (∀ g ∈ w.hosts[i]?, g.grp = none) → Inp U w (O.id d) (sigOk E w [·]) x := by exact fun _ _ _ _ _ _ _ => trivial) (na : ∀ j y ag hd, x ≠ .act j y ag hd := by exact fun _ _ _ _ e => by cases e) : J0 O (feed E i co w x) :=
  Jw.feed G J I m0 m1 c hd pre (fun g u _ _ _ _ _ _ => nr g u) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ e => absurd e (na _ _ _ _)) (fun _ _ _ _ _ _ _ _ y _ _ => ip _ _ _ _ y) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u => u.x0
end LedgerRules.HushGames
