import WalletProgram.OutputArm
/-! What all outputs of a step do to the arm of one act. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v u : World P} {h g : Host P} {i id : Nat} {co : N.I} {a : Arm N} {l : List (Rec P)}
attribute [local irreducible] emit
/-- outputs of host i left; l: the new requests -/
structure Xt (i : Nat) (w v : World P) (h g : Host P) (l : List (Rec P)) : Prop where
  (new : v.hosts[i]? = some g) (lv : g.lv = h.lv) (sh : h.shown.isSome → g.shown.isSome) (kn : h.ln.know ⊆ g.ln.know) (al : w.alarm ⊆ v.alarm)
  (same : v.now = w.now ∧ v.chains = w.chains ∧ v.best = w.best ∧ v.acts = w.acts ∧ v.means = w.means ∧ v.told = w.told) (recs : v.recs = w.recs ++ l) (nw : ∀ r ∈ l, r.ans = none ∧ r.h = i ∧ (.consent ∉ v.alarm → r.pay.isSome → r.use = true))
theorem Xt.refl (x : w.hosts[i]? = some h) : Xt i w w h h [] := ⟨x, rfl, fun t => t, fun _ t => t, fun _ t => t, by simp, by simp, nofun⟩
theorem Xt.trans {f l'} (x : Xt i w v h g l) (y : Xt i v u g f l') : Xt i w u h f (l ++ l') := ⟨y.new, y.lv.trans x.lv, y.sh ∘ x.sh, x.kn.trans y.kn, x.al.trans y.al, by simp [x.same, y.same], by simp [x.recs, y.recs],
  fun r m => (mem_append.1 m).elim (fun m => (x.nw r m).imp_right (.imp_right fun t n => t (mt (y.al ·) n))) (y.nw r)⟩
theorem Xt.fix (x : Xt i w v h g l) : g.own = h.own ∧ g.grp = h.grp ∧ g.st = h.st ∧ g.on = h.on ∧ g.upto = h.upto := by have := x.lv; simp only [Host.lv, Prod.mk.injEq] at this; simp [this]
theorem Xt.sig (x : Xt i w v h g l) : sigOk E v = sigOk E w := by
  funext s; unfold sigOk World.issued; rw [x.recs, flatMap_append, (flatMap_eq_nil_iff (l := l)).2 fun r m => by simp [(x.nw r m).1], append_nil]
theorem Xt.dev (x : Xt i w v h g l) : devB E v = devB E w := by
  funext p q c; unfold devB; simp only [x.recs, any_append]; congr; funext s; congr; funext y; rw [(any_eq_false (l := l)).2 fun r m => by simp [(x.nw r m).1], Bool.or_false]
theorem Xt.key (x : Xt i w v h g l) : keyOf E v = keyOf E w := by
  have : v.joined = w.joined := by funext p s; unfold World.joined; rw [x.recs, filterMap_append, (filterMap_eq_nil_iff (l := l)).2 fun r m => by split <;> simp [Rec.yes, (x.nw r m).1], append_nil]
  have : shared v = shared w := by funext s; simp only [shared, Grp.key, this]
  funext s; simp only [keyOf, accs, this]
theorem Xt.asked (x : Xt i w v h g l) {j y} (t : w.asked j y = true) : v.asked j y = true := by unfold World.asked at *; simp [x.recs, t]
theorem Xt.first (x : Xt i w v h g l) {y} (t : (w.first y).isSome) : v.first y = w.first y := by unfold World.first at *; rw [x.recs, zipIdx_append, find?_append]; revert t; cases find? .. <;> simp
theorem Emy.recs {f o} (a : Emy E i w v h g f o) : ∃ l, v.recs = w.recs ++ l ∧ ∀ r ∈ l, (r.ans = none ∧ r.h = i ∧ (.consent ∉ v.alarm → r.pay.isSome → r.use = true)) ∧ ∃ m q, o = .ask m r.id q := by
  cases o
  case ask => obtain ⟨r, e, p, -, t, -⟩ := a; exact ⟨_, e, fun _ m => mem_singleton.1 m ▸ ⟨⟨p.2.2.2.2.2.2.2.2, p.1, fun n => (t n).1⟩, _, _, by rw [p.2.2.1]⟩⟩
  all_goals exact ⟨[], a.1.trans (append_nil _).symm, fun _ m => absurd m not_mem_nil⟩
theorem Outs.xt {os} (b : Outs i w v h g os) (x : w.hosts[i]? = some h) (s : Fm E i w v) (k : h.ln.know ⊆ g.ln.know) (a : w.alarm ⊆ v.alarm) (e : v.recs = w.recs ++ l) (t : ∀ r ∈ l, r.ans = none ∧ r.h = i ∧ (.consent ∉ v.alarm → r.pay.isSome → r.use = true)) : Xt i w v h g l := by
  obtain ⟨g', c1, c2⟩ := b.kp.get x; obtain rfl : g = g' := Option.some.inj (b.new.symm.trans c1); have r := b.kp.rest
  refine ⟨c1, c2, fun y => ?_, k, a, ⟨r.1, s.same.2.1, s.same.2.2.1, s.same.2.2.2, r.2.2.2.1, r.2.2.2.2.1⟩, e, t⟩
  rcases b.shown with c | ⟨_, _, _, c, -⟩; rwa [c.1]; rw [c]; rfl
theorem emit_xt {o} (x : w.hosts[i]? = some h) : ∃ g f l, Xt i w (emit E i co w o) h g l ∧ g.armed = h.armed.map f ∧ (∀ a, (f a).id = a.id) ∧ Emy E i w (emit E i co w o) h g f o ∧
    (∀ r ∈ l, ∃ m q, o = .ask m r.id q) ∧ ((∀ t, ¬Shows [o] t) → g.shown = h.shown) := by
  obtain ⟨g, f, a1, a2, a3, a4, a5, a6⟩ := emit_arm (E := E) (co := co) (o := o) x; obtain ⟨g', b⟩ := emit_outs (E := E) (co := co) (o := o) x
  obtain rfl : g = g' := Option.some.inj (a1.symm.trans b.new); obtain ⟨l, e, t⟩ := a6.recs
  refine ⟨g, f, l, b.xt x (emit_fm ..) a4 a5 e fun r m => (t r m).1, a2, a3, a6, fun r m => (t r m).2, fun n => ?_⟩
  rcases b.shown with c | ⟨_, _, _, -, c⟩; exact c.1; exact absurd c (n _)
theorem emits_xt : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → ∃ g l, Xt i w (os.foldl (emit E i co) w) h g l
  | [], _, h, x => ⟨h, [], .refl x⟩ | o :: os, _, _, x => let ⟨_, _, _, a, _⟩ := emit_xt (E := E) (co := co) (o := o) x; let ⟨g, _, b⟩ := emits_xt os a.new; ⟨g, _, a.trans b⟩
def NoAsk (os : List (Out N P.Get P.Req P.Job)) (id : Nat) : Prop := ∀ m q, .ask m id q ∉ os
/-- neither asked nor sent: the arm stays -/
theorem emits_still : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → The h.armed a → (NoAsk os a.id ∨ 0 ∈ a.ms ∧ h.grp = none ∧ h.shown.isSome ∧ .consent ∉ (os.foldl (emit E i co) w).alarm) →
    (∀ s f, .send s f ∈ os → ∃ x ∈ a.tx, N.txid (N.tx f) ≠ x) → ∃ g l, Xt i w (os.foldl (emit E i co) w) h g l ∧ The g.armed a ∧ NoAsk os a.id ∧ (∀ r ∈ l, r.id ≠ a.id) ∧ ((∀ t, ¬Shows os t) → g.shown = h.shown)
  | [], _, h, x, t, _, _ => ⟨h, [], .refl x, t, nofun, nofun, fun _ => rfl⟩
  | o :: os, w, h, x, t, n, s => by
    obtain ⟨g, f, l, a1, a2, a3, a4, a5, a6⟩ := emit_xt (E := E) (co := co) (o := o) x; obtain ⟨_, _, b⟩ := emits_xt (E := E) (co := co) os a1.new
    have no (m q) : o ≠ .ask m a.id q := by
      rintro rfl; rcases n with n | n; exact n _ _ mem_cons_self; obtain ⟨_, -, -, -, c, -⟩ := a4; exact ((c (mt (b.al ·) n.2.2.2)).2 n.2.1 n.2.2.1).2 a t rfl n.1
    have : f a = a := by
      cases o <;> first | exact a4.2 a | skip
      · obtain ⟨y, p, q⟩ := s _ _ mem_cons_self; simpa [q] using a4.2.2 a y t p
      · obtain ⟨_, -, -, c, -⟩ := a4; have := c a; rwa [if_neg (by rintro rfl; exact no _ _ rfl)] at this
    obtain ⟨g', l', c1, c2, c3, c4, c5⟩ := emits_still os a1.new (this ▸ a2 ▸ t.map a3) (n.imp (fun n m q y => n m q (mem_cons_of_mem _ y)) fun n => ⟨n.1, a1.fix.2.1 ▸ n.2.1, a1.sh n.2.2.1, n.2.2.2⟩) fun _ _ y => s _ _ (mem_cons_of_mem _ y)
    exact ⟨g', _, a1.trans c1, c2, fun m q y => (mem_cons.1 y).elim (no m q ·.symm) (c3 m q), fun r m => (mem_append.1 m).elim (fun m e => let ⟨_, _, y⟩ := a5 r m; no _ _ (e ▸ y)) (c4 r),
      fun y => (c5 fun t z => y t (shows_cons.2 (.inr z))).trans (a6 fun t z => y t (shows_cons.2 (.inl z)))⟩
theorem sends_nil {os : List (Out N P.Get P.Req P.Job)} {x} (e : ∀ o ∈ os, Sends [o] x = []) (t : a.tx = some x) (s f) (m : .send s f ∈ os) : ∃ x ∈ a.tx, N.txid (N.tx f) ≠ x := ⟨x, t, by simpa [Sends] using e _ m⟩
/-- one good release -/
theorem emits_sent {os x f} (p : w.hosts[i]? = some h) (t : The h.armed a) (n : 0 ∈ a.ms ∧ h.grp = none ∧ h.shown.isSome ∧ .consent ∉ (foldl (emit E i co) w os).alarm) (e : a.tx = some x) (k : w.asked a.id x = true)
    (o : ∀ j, (foldl (emit E i co) w os).asked j x = true → j = a.id) (s : Sends os x = [f]) (y : goodF E w ((w.chain (P.tip h.st)).getD []) f a = true) :
    ∃ g l, Xt i w (foldl (emit E i co) w os) h g l ∧ The g.armed { a with top := max a.top (N.fee f), t0 := w.best.length } ∧ ∀ r ∈ l, r.id ≠ a.id := by
  obtain ⟨l1, z, l2, rfl, s1, s2, s3⟩ := filterMap_eq_cons_iff.1 s; rw [foldl_append, foldl_cons] at *
  obtain ⟨sv, rfl, rfl⟩ : ∃ sv, z = .send sv f ∧ N.txid (N.tx f) = x := by split at s2; split at s2 <;> cases s2; exact ⟨_, rfl, ‹_›⟩; cases s2
  obtain ⟨_, _, b1⟩ := emits_xt (E := E) (co := co) l1 p; obtain ⟨g2, f2, r2, a1, a2, a3, a4, a5, -⟩ := emit_xt (E := E) (co := co) (o := .send sv f) b1.new; obtain ⟨_, _, b3⟩ := emits_xt (E := E) (co := co) l2 a1.new
  obtain ⟨g1, r1, c1, c2, -, c4, -⟩ := emits_still l1 p t (.inr ⟨n.1, n.2.1, n.2.2.1, mt (b3.al <| a1.al ·) n.2.2.2⟩) (sends_nil (fun o m => by simp [Sends, s1 o m]) e); cases b1.new.symm.trans c1.new
  have := a4.2.2 a _ c2 e; rw [if_pos rfl] at this; have := this (c1.asked k) fun j y => o j (b3.asked (a1.asked y))
  rw [if_pos (by simpa only [goodF, valid, World.chain, c1.same, c1.sig, c1.fix] using y), c1.same.2.2.1] at this; have c := c1.trans a1; have t2 := c2.map a3; rw [this, ← a2] at t2
  obtain ⟨g3, r3, d1, d2, -, d4, -⟩ := emits_still l2 a1.new t2 (.inr ⟨n.1, c.fix.2.1 ▸ n.2.1, c.sh n.2.2.1, n.2.2.2⟩) (sends_nil (fun o m => by simp [Sends, filterMap_eq_nil_iff.1 s3 o m]) e)
  exact ⟨g3, _, c.trans d1, d2, fun r m => (mem_append.1 m).elim (fun m => (mem_append.1 m).elim (c4 r) fun m => nomatch a5 r m) (d4 r)⟩
def Pool (w : World P) (id : Nat) : Prop := ∃ y lg u, w.acts[id]? = some (.pay y false lg u)
/-- no new txid: no new debt -/
theorem emits_nil : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → (Pool w id → (∃ a ∈ h.armed, a.id = id) → ∀ m q, .ask m id q ∈ os → (w.first (P.about q)).isSome) →
    ∃ g, (os.foldl (emit E i co) w).hosts[i]? = some g ∧ ∀ b ∈ g.armed, b.id = id → (∃ a ∈ h.armed, a.id = id ∧ b.owe = a.owe) ∨ ∃ y lg u, w.acts[id]? = some (.pay y true lg u)
  | [], _, h, x, _ => ⟨h, x, fun b m e => .inl ⟨b, m, e, rfl⟩⟩
  | o :: os, w, h, x, n => by
    obtain ⟨g, f, l, a1, a2, a3, a4, -⟩ := emit_xt (E := E) (co := co) (o := o) x
    obtain ⟨g', c1, c2⟩ := emits_nil os a1.new fun p ⟨b, u, t⟩ m q y => by have := n (by simpa only [Pool, a1.same] using p) (let ⟨c, u, e⟩ := mem_map.1 (a2 ▸ u); ⟨c, u, (a3 c).symm.trans (e ▸ t)⟩) m q (mem_cons_of_mem _ y); rwa [a1.first this]
    refine ⟨g', c1, fun b m e => (c2 b m e).elim (fun ⟨c, m, e, t⟩ => ?_) fun y => .inr (a1.same.2.2.2.1 ▸ y)⟩
    obtain ⟨d, m', rfl⟩ := mem_map.1 (a2 ▸ m); rw [a3] at e; rw [t]; suffices (f d).owe = d.owe ∨ _ from this.imp_left (⟨d, m', e, ·⟩)
    cases o <;> first | exact .inl (congrArg _ (a4.2 d)) | exact .inl (a4.2.1 d) | skip
    obtain ⟨_, -, -, c, -, k, -⟩ := a4; have c := c d; split at c; rotate_left; exact .inl (congrArg _ c)
    rename_i j; cases j.symm.trans e; rcases k d with k | ⟨k1, ⟨y, _ | _, lg, s, k2⟩, z, _, -, k3⟩; exact .inl k; rotate_left; exact .inr ⟨_, _, _, k2⟩
    have := n ⟨_, _, _, k2⟩ ⟨d, m', e⟩ _ _ mem_cons_self; exact .inl (by rw [k3, k1, oweA, if_neg (by simp [Option.isSome_iff_ne_none.1 this])])
/-- the press of a fresh arm goes out -/
theorem emits_ask {os m q y lg s} (p : w.hosts[i]? = some h) (t : The h.armed a) (n : h.grp = none ∧ h.shown.isSome ∧ .consent ∉ (foldl (emit E i co) w os).alarm) (ac : w.acts[a.id]? = some (.pay y false lg s))
    (ns : (∀ u, ¬Shows os u) ∧ ∀ s f, .send s f ∉ os) (k : .ask m a.id q ∈ os) : let c := (w.chain (P.tip h.st)).getD []; let d := (devB E w h.own q N.gen).map (·.1)
    m = 0 ∧ ∃ g l r l' b, Xt i w (foldl (emit E i co) w os) h g (l ++ [r] ++ l') ∧ The g.armed b ∧ b.id = a.id ∧ 0 ∈ b.ms ∧ (∀ r ∈ l ++ l', r.id ≠ a.id) ∧
      (r.h = i ∧ r.m = 0 ∧ r.id = a.id ∧ r.q = q ∧ r.who = some h.own ∧ r.scr = d ∧ r.lie = false ∧ r.back = false ∧ r.ans = none) ∧
      (b.owe = a.owe ∨ ∃ z n u h' l, d = some (.pay z n) ∧ Xt i w u h h' l ∧ h'.shown = h.shown ∧ b.owe = oweA E u h' c a.id (P.about q) z) ∧
      ∀ z n, d = some (.pay z n) → r.use = true ∧ (a.id, P.about q) ∈ g.ln.know ∧ b.tx = some (P.about q) ∧ b.top = a.top ∧ b.t0 = if a.owe.isNone then c.length else a.t0 := by
  intro c d; let F : Out N P.Get P.Req P.Job → Option (Nat × P.Req) := fun | .ask m j q => if j = a.id then some (m, q) else none | _ => none
  cases e : os.filterMap F; exact absurd (filterMap_eq_nil_iff.1 e _ k) (by simp [F])
  obtain ⟨l1, z, l2, rfl, s1, s2, -⟩ := filterMap_eq_cons_iff.1 e; rw [foldl_append, foldl_cons] at *
  obtain ⟨m', q', rfl⟩ : ∃ m q, z = .ask m a.id q := by unfold F at s2; split at s2; split at s2 <;> cases s2; subst_vars; exact ⟨_, _, rfl⟩; cases s2
  have n1 : NoAsk l1 a.id := fun m q y => by simpa [F] using s1 _ y
  obtain ⟨g1, r1, c1, c2, -, c4, c5⟩ := emits_still (E := E) (co := co) l1 p t (.inl n1) fun _ _ y => absurd (mem_append_left _ y) (ns.2 _ _)
  obtain ⟨g2, f2, r2, a1, a2, a3, ⟨r, e1, e2, e3, e4, e5, e6⟩, -⟩ := emit_xt (E := E) (co := co) (o := .ask m' a.id q') c1.new; obtain ⟨_, _, b3⟩ := emits_xt (E := E) (co := co) l2 a1.new
  cases append_cancel_left (a1.recs.symm.trans e1); have gr := c1.fix.2.1.trans n.1; cases ((e4 (mt (b3.al ·) n.2.2)).2 gr (c1.sh n.2.1)).1
  have ms := e3 a; rw [if_pos rfl] at ms; have cc := c1.trans a1
  obtain ⟨g3, r3, d1, d2, d3, d4, -⟩ := emits_still l2 a1.new (a2 ▸ c2.map a3) (.inr ⟨ms, cc.fix.2.1 ▸ n.1, cc.sh n.2.1, n.2.2⟩) fun _ _ y => absurd (mem_append_right _ (mem_cons_of_mem _ y)) (ns.2 _ _)
  rw [a3] at d3 d4; obtain ⟨⟩ := (mem_cons.1 ((mem_append.1 k).resolve_left (n1 _ _))).resolve_right (d3 _ _)
  have wh : g1.who E 0 = some h.own := by simp [Host.who, Host.g, gr, c1.fix.1]
  simp only [wh, Option.bind_some, c1.dev, World.chain, c1.same, c1.fix] at e2 e5 e6
  exact ⟨rfl, g3, r1, r, r3, _, cc.trans d1, d2, a3 a, ms, fun r m => (mem_append.1 m).elim (c4 r) (d4 r), e2, (e5 a).imp_right fun ⟨_, _, z, j, y1, y2⟩ => ⟨z, j, _, _, _, y1, c1, c5 fun t ⟨_, _, _, _, y⟩ => ns.1 t ⟨_, _, _, _, mem_append_left _ y⟩, y2⟩,
    fun z j y => (e6 a _ _ _ _ z j c2 rfl ac y).imp_right (.imp_left (d1.kn ·))⟩
end LedgerRules.HushGames
