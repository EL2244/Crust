import WalletProgram.ScreenBestTip
/-! Liveness of the screen: the pass, the moves, the clause; ready means on. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {κ : Nat × Option Nat × Nat → Y.K} {w v z : World P} {b : Chain N} {h g h0 : Host P} {n n0 k i : Nat} {co : N.I}
attribute [local irreducible] close feed emit answer pass
theorem far_no {l} (Y : Sync U) (a : Far h n) (c : n ≤ l) : h.fair < need P l := by
  have p := Y.par.2.1; have := Nat.lt_mul_div_succ l p; unfold Far at a; unfold need; refine Nat.lt_of_not_le fun u => ?_
  have := Nat.mul_le_mul_left P.bound.2 (Nat.succ_le_succ u); simp only [Nat.succ_eq_add_one, Nat.mul_add] at *; omega
theorem far0 (Y : Sync U) (a : h.fair = 0) : Far h n := by unfold Far; rw [a]; exact Nat.le_trans (Nat.mul_le_mul_left _ (by have := Y.par.1; omega)) (Nat.le_add_left ..)
theorem Fm.bn (x : Fm E i w v) : (v.best, v.now) = (w.best, w.now) := by rw [x.same.1, x.same.2.2.1]
theorem pNet_bn {y} : ((pNet E i co v y).best, (pNet E i co v y).now) = (v.best, v.now) := by unfold pNet; split; exact (feed_fm ..).bn; rfl
theorem pOld_bn : ((pOld E i co v).best, (pOld E i co v).now) = (v.best, v.now) := by unfold pOld; split; rfl; exact (feed_fm ..).bn
theorem pRep_bn {s x} : ((pRep E i h s co v x).best, (pRep E i h s co v x).now) = (v.best, v.now) := by
  unfold pRep; split; rfl; split; rfl; rw [(feed_fm ..).bn, pBack_same.1, pBack_same.2]
theorem pBeg_bn : ((pBeg i h v).best, (pBeg i h v).now) = (v.best, v.now) := by unfold pBeg; split <;> rfl
abbrev Ih (E : Env N) (Y : Sync U) (κ) (w : World P) := Iw E Y κ w fun _ => Ho Y w.best
variable (f : E.wf = true) (q : U.Uq) (kf : Kf Y κ z)
include f q kf
theorem Iw.beg (I : Ih E Y κ w) (m : Mid U E z w) (a : w.hosts[i]? = some h) : ∃ n, (h.ln.edit = false → Pot Y κ w h n ∧ Ho Y w.best h n) ∧ Iw E Y κ (pBeg i h w) (Xi Y w.best i (S1 Y w.best h n h.gets)) := by
  obtain ⟨u, -, r⟩ := I.hosts i h a; obtain ⟨n, r⟩ : ∃ n, h.ln.edit = false → Pot Y κ w h n ∧ Ho Y w.best h n := by cases e : h.ln.edit; exact (r e).imp fun _ x _ => x; exact ⟨0, nofun⟩
  have J : Iw E Y κ w (Xi Y w.best i (S1 Y w.best h n h.gets)) := ⟨I.files, I.snaps, fun j g c => (I.hosts j g c).imp_right (.imp_right fun s e => by
    by_cases t : j = i; rotate_left; exact (s e).imp fun _ => .imp_right fun x => ⟨(absurd · t), fun _ => x⟩
    subst t; cases a.symm.trans c; exact ⟨n, (r e).1, fun _ => ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, e⟩, fun p ⟨y, s, t⟩ => ⟨p, .inr ⟨y, s, Y.aim (m.cx f q Y.wt) u.v (r e).1.g p t (m.fine f (kf.le m.le).2)⟩⟩⟩, (absurd rfl ·)⟩)⟩
  refine ⟨n, r, ?_⟩; unfold pBeg; refine Iw.ati (S := S1 Y w.best h n h.gets) ?_ (fun _ => ⟨rfl, rfl, id⟩) fun _ _ _ x => x; split; exact J; exact J.atw (Xi.wk S1.wk)
theorem Iw.pass {slow} (c : U.word co) (I : Ih E Y κ w) (m : Mid U E z w) (l : Le (pass E w i h slow co) z) (a : w.hosts[i]? = some h) : Ih E Y κ (pass E w i h slow co) := by
  obtain ⟨n0, r, J⟩ := I.beg f q kf m a
  let Q (S) (v : World P) := (v.best, v.now) = (w.best, w.now) ∧ Iw E Y κ v (Xi Y w.best i S); let S := S1 Y w.best h n0 []; let p (g : Host P) := need P w.best.length ≤ g.fair ∧ h.kn w.best.length ∧ w.best ≠ []
  have fa {g n} (x : S g n) (l : n ≤ w.best.length) : n = w.best.length ∧ (Y.key g.st).isSome ∨ Far g n := by
    obtain ⟨r1, r2⟩ := r x.1.2.2.2; cases e : Y.key h.st; exact .inr ((r1.num.2 e).le x.1.1 x.1.2.1)
    rcases r2.cu (by simp [e]) with t | t; rotate_left; exact .inr (far0 Y (by have := x.1.2.1; omega))
    obtain ⟨t, u | ⟨_, ⟨⟩, _⟩⟩ := x.2 (by simp [e]) t; by_cases j : n = w.best.length; exact .inl ⟨j, t⟩
    refine .inr (Far.le (h := h) (n := n) ?_ (Nat.le_refl _) x.1.2.1); have := r1.num.1; unfold Far; rw [Nat.mul_add]; omega
  let T (g : Host P) := p g → Y.Lit g.st w.best ∧ ∃ a b, g.shown = some (tipOf w.best, w.now, a, b)
  suffices (fun v : World P => v.best = w.best ∧ Iw E Y κ v (Xi Y w.best i (Ho Y w.best))) (LedgerRules.HushGames.pass E w i h slow co) by
    unfold Ih; rw [this.1]; exact this.2.imp fun j _ _ _ _ _ _ y => (Classical.em (j = i)).elim y.1 y.2
  refine pass_rule (Q0 := Q (S1 Y w.best h n0 h.gets)) (Q1 := fun l => Q (S1 Y w.best h n0 l)) (Q2 := fun _ => Q S) (Q3 := Q S) (Q4 := Q fun g n => S g n ∧ (p g → Y.Lit g.st w.best ∧ Y.On g.st w.now))
    (Q5 := Q fun g n => S g n ∧ T g) (Q6 := Q fun g n => ((n = w.best.length ∨ Far g n) ∧ T g ∧ g.upto = h.upto) ∧ Cu Y g) (Q7 := fun v => v.best = w.best ∧ Iw E Y κ v (Xi Y w.best i (Ho Y w.best))) c m l ⟨pBeg_bn, J⟩
    (fun v m m' x => ?_) (fun v r g m m' x => ?_) (fun _ _ => id) (fun v r y m m' x => ?_) (fun v m m' x => ?_) (fun v m m' x => ?_) (fun v m m' x => ?_) (fun v m m' x => ?_) fun v m x => ?_
  all_goals obtain ⟨e0, x⟩ := x; obtain ⟨e, t⟩ := Prod.mk.inj e0
  · exact ⟨pNet_bn.trans e0, by rw [← e] at x m' ⊢; exact x.net f q kf m m' (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨pNet_bn.trans e0, by rw [← e] at x m' ⊢; exact x.net f q kf m m' (.inr ⟨g, rfl, rfl⟩)⟩
  · exact ⟨pRep_bn.trans e0, by unfold S at x ⊢; rw [← e] at x ⊢; exact x.rep f q kf c m m'⟩
  · exact ⟨(feed_fm ..).bn.trans e0, x.feedi f q kf m m'.le fun _ _ _ _ d _ _ _ s o => by unfold S at o ⊢; rw [← e] at o ⊢; exact o.fed d s nofun⟩
  · refine ⟨pOld_bn.trans e0, ?_⟩; cases u : v.hosts[i]? with
    | none => rw [show pOld E i co v = v by unfold pOld LedgerRules.HushGames.feed; simp [u]]; exact x.imp fun j _ _ a _ _ _ y => ⟨fun e => by simp [e, u] at a, y.2⟩
    | some g0 =>
      have x : Iw E Y κ v (Xi Y w.best i fun g n => S g n ∧ g.fair ≤ g0.fair ∧ (p g0 → Sole v ∧ ¬Far g n)) := x.imp fun j g n a bs y r o => ⟨fun j => by
        cases u.symm.trans (j ▸ a); exact ⟨o.1 j, Nat.le_refl _, fun p => ⟨y.1 (e ▸ p.1), fun c => Nat.not_le.2 (far_no Y c (Y.le (m.cx f q Y.wt) bs.v _ _ r.g).1) (e ▸ p.1)⟩⟩, o.2⟩
      refine ((x.imp (X' := Xi Y w.best i fun g n => S g n ∧ g.fair ≤ g0.fair ∧ (p g0 → Y.Lit g.st v.best)) fun j g n _ bs _ r o => ⟨fun j => (o.1 j).imp_right (.imp_right fun y p => ?_), o.2⟩).stale (p := p g0) f q kf m m'
        (fun g n _ _ _ o p => ⟨o.2.2 p, by simpa only [Host.kn, e, o.1.1.2.2.1] using p.2.1⟩) fun _ _ _ _ d s o => ⟨?_, Nat.le_trans s.num.1 o.2.1, fun p => (s.top (o.2.2 p)).1⟩).imp
        fun _ _ _ _ _ _ _ o => ⟨fun j => ⟨(o.1 j).1.1, fun p => e ▸ t ▸ (o.1 j).2 ⟨Nat.le_trans p.1 (o.1 j).1.2.1, p.2⟩⟩, o.2⟩
      · have s := Y.le (m.cx f q Y.wt) bs.v _ _ r.g; obtain ⟨a1, a2⟩ := (fa (o.1 j).1 (e ▸ s.1)).resolve_right (y p).2; obtain ⟨d, d1, d2, d3⟩ := s.2.1 (e ▸ a1) (e ▸ p.2.2) a2
        exact (y p).1 d d1 (e ▸ d2.trans a1) ▸ d3
      · have o := o.1; unfold S at o ⊢; rw [← e] at o ⊢; exact o.fed d s nofun
  · refine ⟨(feed_fm ..).bn.trans e0, x.feedi f q kf m m'.le fun _ _ _ _ d _ _ _ s o => ⟨by have o := o.1; unfold S at o ⊢; rw [← e] at o ⊢; exact o.fed d s nofun, fun p => ?_⟩⟩
    obtain ⟨a1, a2⟩ := o.2 ⟨Nat.le_trans p.1 s.num.1, p.2⟩; rw [← e, ← t] at *; exact (s.top a1).imp_right fun y => y.2.resolve_left fun y => y.2 ⟨a2, rfl⟩
  · refine ⟨(feed_fm ..).bn.trans e0, x.feedi f q kf m m'.le fun _ _ _ _ d _ _ _ s o => ⟨⟨(fa ?_ (e ▸ s.le.2)).imp_left And.left, fun p => ?_, d.cfg.2.2.2.trans o.1.1.2.2.1⟩, fun j => .inl ((s.cur j).resolve_right (·.1 rfl))⟩⟩
    · have o := o.1; unfold S at o ⊢; rw [← e] at o ⊢; exact o.fed d s nofun
    obtain ⟨a1, a2⟩ := o.2 ⟨Nat.le_trans p.1 s.num.1, p.2⟩; rw [← e, ← t] at *; exact (s.top a1).imp_right fun y => y.2.elim (·.1 ▸ a2) id
  · refine ⟨e, x.ati (fun _ => by split <;> simp [Host.sm]) fun g n bs o => ?_⟩
    have (g' : Host P) (s : g'.sm = g.sm) (j : g'.fair = g.fair ∧ g'.gets = g.gets ∧ g'.on = g.on ∧ g'.beat ≤ v.now) : Ho Y w.best g' n := by
      simp only [Host.sm, Prod.mk.injEq] at s; refine ⟨fun _ => o.1.1.imp_right (·.le (Nat.le_refl _) (Nat.le_of_eq j.1)), by simpa only [Cu, s, j] using o.2, fun _ p1 p2 p3 => ?_⟩
      obtain ⟨a1, _, _, a2⟩ := o.1.2.1 ⟨j.1 ▸ p1, by simpa only [Host.kn, s, o.1.2.2] using p2, p3⟩; rw [s.1, s.2.2.2.2.2.2]; exact ⟨a1, _, a2, rfl, t ▸ j.2.2.2⟩
    split; exact this g rfl ⟨rfl, rfl, rfl, bs.num.2⟩; exact this _ rfl ⟨rfl, rfl, rfl, Nat.le_refl _⟩
theorem Ih.feed {x} (I : Ih E Y κ w) (m : Mid U E z w) (l : Le (feed E i co w x) z) (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk w hs pf = true := by exact nofun) : Ih E Y κ (feed E i co w x) := by
  unfold Ih; rw [(feed_fm ..).same.2.2.1]; exact Iw.feed f q kf I m l hd (fun _ _ _ _ => id) fun _ _ _ _ _ d _ u _ _ _ s o => o.fed d u s
end LedgerRules.HushGames
