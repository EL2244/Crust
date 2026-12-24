import WalletProgram.DebtOpens
/-! Debts through a pass. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {O : Owe E Y} {κ : Nat × Option Nat × Nat → Y.K} {w v z : World P} {h g : Host P} {a b : Arm N} {d : O.T} {i p k n m : Nat} {bk : Bool} {co : N.I} {X X' : Nat → Xs P} {S S' : Xs P} {x : In N P.Msg P.Req P.Rep}
attribute [local irreducible] close feed emit answer pass
def XS (i : Nat) (S : Xs P) (j : Nat) : Xs P := if j = i then S else X0
theorem at_le {f} : Le w (w.at i f) := ⟨Nat.le_refl _, prefix_rfl, fun _ t => t, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩
theorem Dh.imp {Z Z'} (u : Dh O w h a d Z) (s : ∀ φ c, Y.Lit h.st c → c <:+ w.best → O.l0 d ≤ c.length → Z φ c → Z' φ c) : Dh O w h a d Z' :=
  let ⟨φ, c, p1, p2, p3, p4, p5, p6⟩ := u.ph; ⟨u.the, u.arm, u.hst, u.num, u.sn, u.due, φ, c, p1, p2, p3, p4, p5, s _ _ p2 p3 p4 p6⟩
theorem Jw.imp (J : Jw O w (XS i S)) (s : ∀ h a d k bk φ c Z, w.hosts[i]? = some h → h.ln.edit = false → Dr O w i h.own d k bk → Dh O w h a d Z → Y.Lit h.st c → c <:+ w.best → O.l0 d ≤ c.length → S h.xv a.t0 k bk φ c → S' h.xv a.t0 k bk φ c) : Jw O w (XS i S') :=
  fun j h t u e id tk => (J j h t u e id tk).imp_right fun ⟨a, d, k, bk, q, y, o⟩ => ⟨a, d, k, bk, q, y, by
    unfold XS at o ⊢; split; rename_i c; subst c; rw [if_pos rfl] at o; exact o.imp fun _ _ => s _ _ _ _ _ _ _ _ t e y o; rwa [if_neg ‹_›] at o⟩
theorem Jw.ati {f : Host P → Host P} {F : Host P → Arm N → Arm N} (J : Jw O w (XS i S)) (t : ∀ h, (f h).sm = h.sm ∧ (f h).armed = h.armed.map (F h) ∧ ∀ a, (F h a).id = a.id ∧ ((F h a).owe = none ∨ (F h a).owe = a.owe))
    (s : ∀ h a d k bk, w.hosts[i]? = some h → h.ln.edit = false → The (f h).armed (F h a) → Dr O w i h.own d k bk → Dh O w h a d (S h.xv a.t0 k bk) → (F h a).owe = none ∨ Dh O w (f h) (F h a) d (S' (f h).xv (F h a).t0 k bk)) : Jw O (w.at i f) (XS i S') :=
  J.map at_le (Nat.le_refl _) fun j g m => .inr <| by
    obtain ⟨h, q, rfl⟩ := at_inv m; unfold XS; by_cases c : i = j
    · subst c; simp only [ite_true]; exact ⟨h, F h, q, (t h).1, (t h).2.1, (t h).2.2, fun a d k bk _ e u y o => (s h a d k bk q e u y o).imp (fun r _ j => by simp [r] at j) fun ⟨a, b, c, d, e, f, g⟩ => ⟨bk, ⟨y.r0, y.rx, y.dev, y.act⟩, a, b, c, d, e, f, g⟩⟩
    · simp only [c, Ne.symm c, ite_false]; exact ⟨h, id, q, rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩, fun a d k bk _ _ _ y ⟨a, b, c, d, e, f, g⟩ => .inr ⟨bk, ⟨y.r0, y.rx, y.dev, y.act⟩, a, b, c, d, e, f, g⟩⟩
theorem Jw.feedi {Z} (G : Gl O κ z) (J : Jw O w (XS i S)) (I : Iw E Y κ w Z) (m0 : Mid U E z w) (m1 : Mid U E z (LedgerRules.HushGames.feed E i co w x)) (c : U.word co)
    (cb : ∀ h g d k bk t t' φ ψ c c' n m, Dr O w i h.own d k bk → Stp Y w x h g n m → Tr O w x h g d t t' φ ψ c c' → S h.xv t k bk φ c → S' g.xv t' k bk ψ c') (bw : ∀ s t k bk φ c, S s t k bk φ c → w.now ≤ s.2.2.1 + N.gap)
    (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk w hs pf = true := by exact nofun) (pre : ∀ g ∈ w.hosts[i]?, Pre E w g x := by exact fun _ _ => trivial) (ip : ∀ h d k bk s t φ c, Dr O w i h d k bk → S s t k bk φ c → Inp U w (O.id d) (sigOk E w [·]) x := by exact fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (na : ∀ j y ag hd, x ≠ .act j y ag hd := by exact nofun) : Jw O (LedgerRules.HushGames.feed E i co w x) (XS i S') :=
  J.feed G I m0 m1 c hd pre (fun _ _ _ _ _ _ _ o _ _ => bw _ _ _ _ _ _ (by simpa [XS] using o)) (fun _ e => by simp [XS, e]) (fun _ _ _ _ _ _ _ e => absurd e (na _ _ _ _)) (fun _ _ _ _ _ _ _ _ y o _ _ _ => ip _ _ _ _ _ _ _ _ y (by simpa [XS] using o)) (by simpa [XS] using cb)
def XG (on : List Nat) (p : Prop) (now L : Nat) (s : P.St × List Nat × Nat × Nat) (t : Nat) : Prop := s.2.1 = on ∧ (p ∧ now ≤ s.2.2.1 + N.gap) ∧ (now ≤ s.2.2.1 + 7 ∨ t = L)
def XB (on : List Nat) (p : Prop) (now : Nat) (b : Chain N) (l : Nat → Bool → Prop) : Xs P := fun s t k bk φ c => XG on p now b.length s t ∧ c = b ∧ ∀ r, φ = .ask r → bk = false ∧ t = b.length ∨ l k bk
theorem Tr.xg {t t' φ ψ c c' on p} (r : Tr O w x h g d t t' φ ψ c c') (y : XG on p w.now w.best.length h.xv t) : XG on p w.now w.best.length g.xv t' :=
  ⟨r.fix.1.trans y.1, by simpa only [Host.xv, r.fix] using y.2.1, y.2.2.imp (fun e => by simp only [Host.xv, r.fix] at e ⊢; exact e) fun e => r.t0.elim (·.trans e) id⟩
theorem Tr.xb {t t' φ ψ c c' on p l l'} (r : Tr O w x h g d t t' φ ψ c c') (y : XB on p w.now w.best l h.xv t k bk φ c) (s : (∀ y, x = .rep 0 (O.q d) (some y) → ¬O.Yes d y) → l k bk → l' k bk) : XB on p w.now w.best l' g.xv t' k bk ψ c' :=
  ⟨r.xg y.1, r.ch.2.1.eq_of_length_le (y.2.1 ▸ r.ch.1.length_le), fun j e => (y.2.2 j ((r.ask j e).1.trans e)).imp (.imp_right fun e => r.t0.elim (·.trans e) id) (s (r.ask j e).2)⟩
theorem sig_of {r y} (m : r ∈ w.recs) (e : r.ans.join = some y) : ∀ g ∈ y.2, sigOk E w [g] = true := fun g u => by
  simp only [sigOk, all_cons, all_nil, Bool.and_true, Bool.or_eq_true, contains_iff_mem, World.issued, mem_flatMap]; exact .inl ⟨r, m, by simpa [e] using u⟩
theorem Jw.rep {Z slow r l p} (G : Gl O κ z) (J : Jw O v (XS i (XB h.on p v.now v.best fun j bk => bk = false ∧ j ∈ k :: l))) (I : Iw E Y κ v Z) (zw : ∀ j h g n, Wk h g → Z j h n → Z j g n) (c : U.word co) (e : v.recs[k]? = some r)
    (m0 : Mid U E z v) (m1 : Mid U E z (pRep E i h slow co v (r, k))) : Jw O (pRep E i h slow co v (r, k)) (XS i (XB h.on p v.now v.best fun j bk => bk = false ∧ j ∈ l)) ∧ ∀ j t, j ≠ k → v.recs[j]? = some t → (pRep E i h slow co v (r, k)).recs[j]? = some t := by
  unfold pRep at m1 ⊢; dsimp only at m1 ⊢; split
  · rename_i q; refine ⟨J.imp fun g a d j bk φ c _ _ _ y o _ _ _ s => ⟨s.1, s.2.1, fun t u => (s.2.2 t u).imp_right fun u => ⟨u.1, (mem_cons.1 u.2).resolve_left ?_⟩⟩, fun _ _ _ => id⟩
    rintro rfl; obtain ⟨t, t1, t2, t3, -⟩ := y.r0; cases e.symm.trans t1; have := o.hst.2.1; rw [show g.on = h.on from s.1.1] at this; simp [t2, t3, u.1, this] at q
  split
  · refine ⟨J.ati (F := fun _ a => if a.id == r.id then { a with t0 := v.best.length } else a) (fun _ => ⟨rfl, rfl, fun _ => by split <;> simp⟩) fun g a d j bk _ _ t y o => .inr ?_, fun _ _ _ => id⟩
    refine o.to (.refl _) rfl rfl t (by split <;> rfl) (by have := o.num; split <;> simp <;> omega) ⟨fun _ t => t, rfl, rfl, Nat.le_refl _⟩ fun φ c s => ?_; split
    · exact ⟨⟨s.1.1, s.1.2.1, .inr rfl⟩, s.2.1, fun t u => .inl ⟨(s.2.2 t u).elim (·.1) (·.1), rfl⟩⟩
    · refine ⟨s.1, s.2.1, fun t u => (s.2.2 t u).imp_right fun u => ⟨u.1, (mem_cons.1 u.2).resolve_left ?_⟩⟩; rintro rfl; obtain ⟨t, t1, t2, -⟩ := y.r0; cases e.symm.trans t1; simp_all [o.arm.1]
  rename_i q _; rw [if_neg q, if_neg ‹_›] at m1; simp only [Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, Bool.not_eq_true] at q
  have J1 := J.answer (k := k) (no := false) c (G.hb v m0).2; have I2 := I.back (co := co) (k := k) zw; have m2 := m0.go (go_back (k := k) c .refl) ((feed_fm ..).le.trans m1.le); have sm := pBack_same (E := E) (w := v) (k := k) (co := co)
  obtain ⟨s, s1, s2, s3, s4⟩ : ∃ s, (LedgerRules.HushGames.answer E v k co false).recs[k]? = some s ∧ s.ans ≠ none ∧ (s.q = r.q ∧ s.m = r.m ∧ s.h = r.h ∧ s.lie = r.lie ∧ s.back = r.back) ∧ ∀ j, j ≠ k → (LedgerRules.HushGames.answer E v k co false).recs[j]? = v.recs[j]? := by
    rcases (answer_eq (E := E) (w := v) (k := k) (co := co) (no := false)).2.2.2 with ⟨b, d⟩ | ⟨_, _, _, _, _, y, _, b⟩ <;> rw [b]; exact ⟨r, e, d r e (by intro x; simp [x] at q), by simp, fun _ _ => rfl⟩
    cases e.symm.trans y; exact ⟨_, getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, nofun, by simp, fun _ n => getElem?_set_ne n.symm⟩
  have og := (go_back (U := U) (E := E) (v := v) (k := k) c .refl).2.1
  have sw : s.who = r.who := let ⟨_, a, b⟩ := answer_le.recs k r e; Option.some.inj (a.symm.trans s1) ▸ congrArg (·.who) b.1
  unfold pBack at *; dsimp only at *; rw [← sm.1, ← sm.2] at J1 ⊢; generalize LedgerRules.HushGames.answer .. = u at *; rw [s1] at m1 ⊢; generalize hu : World.mk _ _ _ _ _ _ _ _ _ _ (u.recs.modify k _) _ _ _ = u' at *
  have r1 : u'.recs[k]? = some { s with back := true } ∧ ∀ j, j ≠ k → u'.recs[j]? = u.recs[j]? := by subst hu; exact ⟨by simp [s1], fun j n => by simp [getElem?_modify, n.symm]⟩
  have re : u'.recs.map (·.e) = u.recs.map (·.e) := by subst hu; exact map_modify' (by exact fun _ => rfl) ..
  have l2 : Le u u' := by subst hu; exact ⟨Nat.le_refl _, prefix_rfl, fun _ t => t, prefix_rfl, recs_e re⟩
  have ox {j id} (n : Nat) (t) (y : u'.recs[n]? = some t) (o : t.opn j id) : u.recs[n]? = some t := (r1.2 n (by rintro rfl; cases r1.1.symm.trans y; cases o.2.2.1)).symm.trans y
  have J2 : Jw O u' (XS i fun s' t j bk φ c => XB h.on p u.now u.best (fun j bk => bk = false ∧ j ∈ l ∨ j = k) s' t j bk φ c ∧ (j = k ∨ ∀ t, u'.recs[j]? = some t → s.use = true → s.id ≠ t.id)) :=
    J1.map l2 (hu ▸ Nat.le_refl _) fun j g a => .inr ⟨g, id, by subst hu; exact a, rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩, fun a d n bk _ _ t y o => .inr <| by
      have dh {Z} (f) : Dh O u' g a d Z := o.to l2 (hu ▸ rfl) rfl t rfl ⟨Nat.le_refl _, o.num.2.2.1⟩ ⟨fun _ t => t, rfl, rfl, Nat.le_refl _⟩ f
      obtain ⟨t, t1, t2, t3, t4⟩ := y.r0; by_cases nk : n = k
      · subst nk; cases s1.symm.trans t1; have ji : j = i := t2.1.symm.trans (s3.2.2.1.trans q.1.1.1.1)
        refine ⟨true, ⟨⟨_, r1.1, t2, rfl, .inr (t4.resolve_left fun t => s2 t.2.1)⟩, fun n t a b => y.rx n t (ox n t a b) b, fun c u => let ⟨z, y, s, t⟩ := y.dev c u; ⟨z, y, l2.dev s, t⟩, hu ▸ y.act⟩, dh fun φ c s => ?_⟩
        simp only [XS, ji, ite_true] at s ⊢; exact ⟨⟨s.1, s.2.1, fun _ _ => .inr (.inr rfl)⟩, .inl trivial⟩
      refine ⟨bk, y.to l2 (fun _ a _ => (r1.2 n nk).trans a) (fun n t a b => ⟨t, ox n t a b, b⟩) fun wd => ⟨hu ▸ wd.1, fun t a => ?_⟩, dh fun φ c s' => ?_⟩
      · obtain ⟨t', a, b⟩ := mem_map.1 (show t.e ∈ u.recs.map (·.e) from re ▸ mem_map_of_mem a); have := wd.2 t' a
        rw [← hu]; unfold Rec.yes Rec.pay at this ⊢; rwa [show t'.id = t.id from congrArg (·.id) b, show t'.ans = t.ans from congrArg (·.ans) b, show t'.scr = t.scr from congrArg (·.scr) b, show t'.round = t.round from congrArg (·.round) b] at this
      unfold XS at s' ⊢; split; rotate_left; rwa [if_neg ‹_›] at s'
      rename_i ji; rw [if_pos ji] at s'; refine ⟨⟨s'.1, s'.2.1, fun a b => (s'.2.2 a b).imp_right fun b => .inl ⟨b.1, (mem_cons.1 b.2).resolve_left nk⟩⟩, .inr fun t' a b c => nk (y.rx k s s1 ?_).symm⟩
      cases t1.symm.trans ((r1.2 n nk).symm.trans a); exact ⟨c.trans t2.2.2.1, s3.2.2.1.trans (q.1.1.1.1.trans ji.symm), s3.2.2.2.2.trans q.1.1.2, .inl b⟩⟩
  have yes {o d bk} (y : Dr O u' i o d k bk) : ∃ t, s.ans = some (some t) ∧ O.Yes d t ∧ r.m = 0 ∧ r.q = O.q d := by
    obtain ⟨t, t1, t2, -, t4⟩ := y.r0; cases r1.1.symm.trans t1; obtain ⟨t, a, b⟩ := t4.resolve_left fun t => s2 t.2.1; exact ⟨t, a, b, s3.2.1 ▸ t2.2.1, s3.1 ▸ t2.2.2.2.1⟩
  refine ⟨?_, fun j t n a => let ⟨_, b, _⟩ := (feed_fm (E := E) i co u' _).recs; b ▸ (getElem?_append_left (List.getElem?_eq_some_iff.1 ((r1.2 j n).trans ((s4 j n).trans a))).1).trans ((r1.2 j n).trans ((s4 j n).trans a))⟩
  rw [show u.now = u'.now from hu ▸ rfl, show u.best = u'.best from hu ▸ rfl] at J2 ⊢
  refine J2.feedi G I2 m2 m1 c (fun _ _ d j _ _ _ _ _ _ _ _ _ y _ t o => t.xb o.1 fun a b => b.resolve_right ?_) (fun _ _ _ _ _ _ o => o.1.1.2.1.2) nofun (fun g a => .inl ?_) fun _ d j _ _ _ _ _ y o => ?_
  · rintro rfl; obtain ⟨t, t1, t2, t3, t4⟩ := yes y; exact a t (by simp [t1, t3, t4]) t2
  · obtain ⟨t0, t1, t2⟩ := (m0.who r (mem_of_getElem? e)).2 q.1.1.1.2 q.1.1.2; obtain ⟨t', t3, t4⟩ := who_og (E := E) (i := i) (h := g) og (by subst hu; exact a); cases (q.1.1.1.1 ▸ t1 : _ = _).symm.trans t3
    exact ⟨_, mem_of_getElem? r1.1, s3.1, by cases y : s.ans <;> simp_all, sw.trans (t4 ▸ t2)⟩
  · rw [Option.bind_some]; cases a : s.ans.join; rotate_left; exact sig_of (mem_of_getElem? r1.1) a
    refine ⟨_, mem_of_getElem? r1.1, s3.2.2.2.1.trans q.1.1.1.2, s3.1, fun b => ?_⟩; obtain ⟨t, t1, t2, -⟩ := y.r0
    exact t2.2.2.1 ▸ o.2.resolve_left (by rintro rfl; obtain ⟨t, t1, -⟩ := yes y; simp [t1] at a) t t1 b
end LedgerRules.HushGames
