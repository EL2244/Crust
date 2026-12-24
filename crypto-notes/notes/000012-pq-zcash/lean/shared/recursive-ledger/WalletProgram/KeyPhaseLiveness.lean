import WalletProgram.KeyPhaseRequests
import WalletProgram.ScreenLiveness
/-! Liveness in the key phase: passes bring the keys; the roster is kept; devices that are on have their cards in. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step Kf
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {U : Univ L.prog} {G : HushGames.Env N} {w v z : World L.prog} {Φ : Fd U G} {h g : WH L} {X : Xq} {i : Nat} {co : N.I} (Λ : LawsQ L U G)
attribute [local irreducible] close feed emit answer pass
theorem rec_who (m : Mid U G z w) {k : Nat} {r p} (a : w.recs[k]? = some r) (b : r.lie = false) (c : r.back = false) (d : w.hosts[r.h]? = some h) (e : h.who G r.m = some p) : r.who = some p := by
  obtain ⟨_, t1, t2⟩ := (m.who r (mem_of_getElem? a)).2 b c; cases d.symm.trans t1; exact t2.trans e
theorem stage_le {c : Cfg N} {s : KS (L.env c)} : stage s ≤ 2 := by unfold stage; (repeat' split) <;> omega
include Λ
theorem Iq.same (I : Iq w Φ X No) (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) (f : ∀ (j : Nat) g, v.hosts[j]? = some g → ∃ h, w.hosts[j]? = some h ∧ g.st = h.st ∧ Nx h g := by exact fun _ g a => ⟨g, a, rfl, .refl⟩)
    (r : ∃ l, v.recs = w.recs ++ l := by exact ⟨[], (List.append_nil _).symm⟩) (t : v.vault = w.vault := by rfl) : Iq v Φ X No :=
  I.soft Λ m n l fun j g a => let ⟨h, p, q, s⟩ := f j g a; ⟨h, p, q, s, fun _ _ u _ => t ▸ u, fun _ _ _ _ _ _ _ o => .inl (o.app r.choose_spec)⟩
theorem Iq.at {f} (I : Iq w Φ X No) (m : Mid U G z w) (n : Mid U G z (w.at i f)) (a : ∀ h, (f h).st = h.st ∧ Nx h (f h) := by exact fun _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => id, by simp [LedgerRules.HushGames.Host.arms]⟩) : Iq (w.at i f) Φ X No :=
  I.same Λ m n ((Fm.refl (E := G) (i := i) w).at fun h => by rw [(a h).2.fix.1, (a h).2.fix.2.1]).le fun _ _ u => let ⟨h, p, e⟩ := at_inv u; ⟨h, p, by rw [e]; split; exact a h; exact ⟨rfl, .refl⟩⟩
theorem Iq.ans {k no} (I : Iq w Φ X No) (m : Mid U G z w) (n : Mid U G z (answer G w k co no)) : Iq (answer G w k co no) Φ X No := by
  rcases answer_do (E := G) (w := w) (k := k) (co := co) (no := no) with ⟨e, -⟩ | ⟨r, p, r1, r2, r3, ⟨_, _, e1⟩, -, e2⟩; (rw [e]; exact I)
  refine I.soft Λ m n answer_le fun j g a => ?_; obtain ⟨h, b, e⟩ := Option.map_eq_some_iff.1 (e2 j ▸ a)
  refine ⟨h, b, by subst e; split <;> rfl, by subst e; split <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, by first | exact fun _ => id | exact filter_sublist.subset, by simp [HushGames.Host.arms, HushGames.Host.reset]⟩, fun _ _ u _ => by rw [answer_eq.1.2.2.2.2.2.2.1]; exact u, ?_⟩
  rintro _ o p' _ A u ⟨s, y, w1, w2, w3, w4⟩ ⟨k', t, t1, ⟨rfl, rfl, rfl, t2⟩, t3, t4, t5⟩; left
  by_cases c : k = k'; rotate_left; exact ⟨k', t, by rw [e1, getElem?_set_ne c, t1], ⟨rfl, rfl, rfl, t2⟩, t3, t4, t5⟩
  subst c; cases r1.symm.trans t1; cases r2.symm.trans (rec_who m r1 t2 t3 b u); have kw := (mid_kw Λ m).1; have np := ans_pay (kw.recs r (mem_of_getElem? r1)) r2 w1 w4
  refine ⟨k, _, (congrArg (·[k]?) e1).trans (getElem?_set_self (List.getElem?_eq_some_iff.1 r1).1), ⟨rfl, rfl, rfl, t2⟩, t3, ?_, t5⟩
  cases no; simp [will_dev Λ ((kw.at b).who Λ u).2.1 w1 w2, w3, Option.filter]; subst e; simp [t3, np] at o
theorem Iq.re {σ A B o} (I : Iq w Φ (some (i, σ, A, o)) No) (m : Mid U G z w) (f : ∀ k r p s y, w.recs[k]? = some r → r.h = i → r.lie = false → r.back = false → r.m ∈ o → r.who = some p → Ans L G p r.q s y → (∀ z n, s ≠ .pay z n) → A k → B k) :
    Iq w Φ (some (i, σ, B, o)) No := fun j h a => by
  obtain ⟨s, p, q, r⟩ := I j h a; refine ⟨s, p, fun _ _ _ e => by cases e; exact q _ _ _ rfl, fun τ C u => ?_⟩
  rcases u with u | u | ⟨_, ⟨⟩⟩; exact r _ _ (.inl u); exact r _ _ (.inr (.inl u))
  refine (r σ A (.inr (.inr ⟨_, rfl⟩))).imp_right fun r c t u p d y z => (r c t u p d y z).imp_right (.imp_left ?_)
  rintro ⟨k, t, t1, ⟨rfl, rfl, rfl, t2⟩, t3, t4, t5⟩; have e := rec_who m t1 t2 t3 a d; obtain ⟨_, _, w1, -, -, w4⟩ := will Λ m a s c u d z ((m.fin.ins.le m.le).rq t (mem_of_getElem? t1) p e)
  exact ⟨k, t, t1, ⟨rfl, rfl, rfl, t2⟩, t3, t4, t5.imp_left (f k t p _ _ t1 rfl t2 t3 ((q _ _ _ rfl).1 u) e w1 w4)⟩
omit Λ in
def Lf (u : World L.prog) (l : List (Rec L.prog × Nat)) (k : Nat) : Prop := k ∈ l.map (·.2) ∧ ∀ r ∈ u.recs[k]?, r.back = false
theorem Iq.rep {σ slow u x l} (c : U.word co) (I : Iq v Φ (some (i, σ, Lf u (x :: l), h.on)) No) (m : Mid U G z v) (n : Mid U G z (pRep G i h slow co v x)) (le : Le u v) (a : u.recs[x.2]? = some x.1) (s0 : x.1.seen0 G) (wu : Who G u) (gu : Go U G u v) :
    Iq (pRep G i h slow co v x) Φ (some (i, σ, Lf u l, h.on)) No := by
  obtain ⟨r, k⟩ := x; dsimp only at a s0
  have tl {v t k'} (le : Le u v) (t1 : v.recs[k']? = some t) (y : Lf u ((r, k) :: l) k') (f : k' = k → r.back = false → (t.h, t.m, t.q, t.who, t.lie) = (r.h, r.m, r.q, r.who, r.lie) → False) : Lf u l k' :=
    ⟨(mem_cons.1 y.1).resolve_left fun e => by cases e; obtain ⟨_, p, q⟩ := le.recs _ _ a; cases t1.symm.trans p; exact f rfl (y.2 r a) (congrArg (fun t => (t.h, t.m, t.q, t.who, t.lie)) q.1 :), y.2⟩
  have lz := n.le; unfold pRep at n lz ⊢; dsimp only at n lz ⊢; split
  · exact I.re Λ m fun _ t _ _ _ t1 t2 t3 _ t5 t6 _ _ y => tl le t1 y fun _ b e => by simp_all
  rw [if_neg ‹_›] at n lz; split
  · rw [if_pos ‹_›] at n; refine Iq.at Λ (I.re Λ m fun _ t _ _ _ t1 t2 t3 _ t5 t6 w1 w4 y => tl le t1 y fun _ b e => ?_) m n
    simp only [Prod.mk.injEq] at e; have := ans_pay s0 (e.2.2.2.1 ▸ t6) (e.2.2.1 ▸ w1) w4; simp_all
  rw [if_neg ‹_›] at n lz; rename_i y _; simp only [Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, Bool.not_eq_true] at y
  have l2 := (feed_fm ..).le.trans lz; have m2 := m.go (go_back (k := k) c .refl) l2; have l1 : Le (answer G v k co false) (pBack G co v k) := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, recs_e (map_modify' (by exact fun _ => rfl) ..)⟩
  have m1 := m.go (Go.refl.answer (k := k) (no := false) c) (l1.trans l2); have J := I.ans Λ m m1; obtain ⟨s, s1, s2⟩ := (le.trans (answer_le (E := G) (k := k) (co := co) (no := false))).recs k r a
  have e : (s.h, s.m, s.q, s.who) = (r.h, r.m, r.q, r.who) := (congrArg (fun t => (t.h, t.m, t.q, t.who)) s2.1 :); simp only [Prod.mk.injEq] at e
  obtain ⟨an, sa⟩ : ∃ an, s.ans = some an := Option.ne_none_iff_exists'.1 <| by
    rcases (answer_eq (E := G) (w := v) (k := k) (co := co) (no := false)).2.2.2 with ⟨b, d⟩ | ⟨_, _, _, _, _, y, _, b⟩ <;> rw [b] at s1; exact d s s1 (by rw [e.2.2.2]; intro x; simp [x] at y)
    rw [getElem?_set_self (List.getElem?_eq_some_iff.1 y).1] at s1; cases s1; nofun
  have bk : (pBack G co v k).recs[k]? = some { s with back := true } := by simp [pBack, s1]
  simp only [s1, Option.bind_some, sa, Option.join_some] at n ⊢
  refine (Iq.feed Λ (J.soft Λ m1 m2 l1 fun j g b => ⟨g, b, rfl, .refl, fun _ _ u _ => u, ?_⟩) m2 n (fun t u => ⟨fun _ _ _ f => ?_, fun _ _ _ => nofun⟩) fun _ _ _ => id).re Λ n fun k' t _ _ _ t1 _ _ t4 _ _ _ _ y => tl (le.trans (answer_le.trans (l1.trans (feed_fm ..).le))) t1 y fun f _ _ => ?_
  · rintro _ o p _ A u ⟨_, y', w1, w2, -⟩ ⟨k', t, t1, ⟨rfl, rfl, rfl, t2⟩, t3, t4, t5⟩
    by_cases f : k = k'; rotate_left; exact .inl ⟨k', t, by simp [pBack, getElem?_modify, f, t1], ⟨rfl, rfl, rfl, t2⟩, t3, t4, t5⟩
    subst f; cases s1.symm.trans t1; cases an; exact absurd sa t4
    obtain ⟨_, _, p1, -, ⟨⟨-, sd, d1, co', _, -, d2, -⟩, -⟩, -⟩ := (mid_kw Λ m1).2.rc _ (mem_map_of_mem (mem_of_getElem? s1)) _ sa; cases (rec_who m1 s1 t2 t3 b u).symm.trans p1
    obtain ⟨_, d3, -⟩ := w1 sd d1 co'; cases d2.symm.trans d3; have := e.1.trans y.1.1.1.1; exact .inr ⟨this, g, this ▸ b, y'.1, y'.2, by rw [e.2.1, e.2.2.1]; rfl, w2⟩
  · cases f; obtain ⟨t0, t1, t2⟩ := (wu r (mem_of_getElem? a)).2 y.1.1.1.2 y.1.1.2; obtain ⟨t', t3, t4⟩ := who_og (E := G) (go_back (k := k) c gu).2.1 u; cases (y.1.1.1.1 ▸ t1 : _ = _).symm.trans t3
    exact .inl ⟨_, mem_of_getElem? bk, e.2.2.1, sa, e.2.2.2.trans (t4 ▸ t2)⟩
  · subst f; obtain ⟨_, f, -⟩ := (feed_fm (E := G) i co (pBack G co v k') (.rep r.m r.q an)).recs; rw [f, getElem?_append_left (List.getElem?_eq_some_iff.1 bk).1, bk] at t1; cases t1; cases t4
omit Λ in
theorem KG.cards {γ c} {s : KS (L.env c)} (k : KG w γ c s) {J : List Nat} (n : J.Nodup) (a : ∀ m ∈ J, ∃ d, (m, d) ∈ s.cards) : J.length ≤ s.en.seen.length := by
  have := nodup_le (a := J.map toString) (b := s.en.seen) (pairwise_map.2 (n.imp fun u e => u (Nat.repr_injective e))) fun x u => by
    obtain ⟨m, u1, rfl⟩ := mem_map.1 u; obtain ⟨d, y⟩ := a m u1; obtain ⟨_, -, y, -⟩ := k.crd _ y; exact y.2
  simpa using this
/-- all members on, all requests answered: the keys are in -/
theorem all_done (m : Mid U G z w) (a : w.hosts[i]? = some h) (s : Sq G w h) (x : Gd w Φ h) (y : AllOn G h) (d : ∀ m ∈ h.on, ∀ p, h.who G m = some p → ∀ q, Rq h.ks m q → Gt h.ks m q.2) : h.ks.key.isSome := by
  obtain ⟨γ, e, y⟩ := y; have k := (((mid_kw Λ m).1.at a).gr e).1; have wf := grp_wf Λ.wf (g_mem e); have n := k.n.1; have o := ne_nil_of_mem (y 0 (by omega)).1
  have d (q) (j) (l : j < (L.env h.st.1).n) (r) : Gt h.ks j q := let ⟨p, u⟩ := Option.isSome_iff_exists.1 (y j (n ▸ l)).2; d j (y j (n ▸ l)).1 p u (_, q) ⟨rfl, l, r⟩
  cases ro : h.ks.en.ros with
  | some R =>
    have := k.cards nodup_range fun j u => d (.enrol R) j (mem_range.1 u) ⟨by omega, ro⟩; cases z : h.ks.key; rotate_left; rfl
    have c := k.cnt z; rw [length_range] at this; split at c <;> omega
  | none =>
    cases f : h.file; rotate_left; obtain ⟨R, r, -⟩ := (s.file o γ e).1 f; cases ro.symm.trans (k.ros R r)
    have fd := ((s.file o γ e).2 f).1; rcases x with x | x | ⟨_, x, t⟩; cases e.symm.trans (who_one x).1; cases f.symm.trans x
    have r1 := Φ.r1 m a x t (got_some.2 fun j l => d .leaf j l ⟨by omega, fd, ro⟩); obtain ⟨R, r⟩ := Option.isSome_iff_exists.1 r1
    have := got_some.2 fun j l => d (.share R) j l ⟨by omega, fd, ro, r⟩; rw [s.whole o ro r1] at this; cases this
omit Λ in
theorem stage_two (k : KH U G w h) (s : Sq G w h) (o : h.on ≠ []) (x : h.grp = none ∨ h.file = true) : stage h.ks = 2 := if_pos <| by
  rcases k.cases with e | ⟨γ, e⟩; exact .inl (by simp [(k.one e).cfg.1]); obtain ⟨R, r, -⟩ := (s.file o γ e).1 (x.resolve_left fun x => nomatch e.symm.trans (who_one x).1); exact .inr (by rw [(k.gr e).1.ros R r]; rfl)
theorem Iq.add {o} (I : Iq w Φ X No) (m : Mid U G z w) (a : ∀ g ∈ w.hosts[i]?, g.on ⊆ o) : ∃ σ, ∀ A : Nat → Prop, (∀ k r, w.recs[k]? = some r → r.back = false → A k) → Iq w Φ (some (i, σ, A, o)) No := by
  refine ⟨(w.hosts[i]?.map fun h => stage h.ks).getD 0, fun A f j h b => ?_⟩; obtain ⟨s, p, -, r⟩ := I j h b
  refine ⟨s, p, fun _ _ _ e => by cases e; rw [b]; exact ⟨a h b, p, fun o x => Nat.le_of_eq (stage_two ((mid_kw Λ m).1.at b) s o x).symm⟩, fun τ C u => ?_⟩; rcases u with u | u | ⟨_, ⟨⟩⟩; exact r _ _ (.inl u); exact r _ _ (.inr (.inl u))
  rw [b]; exact ⟨Nat.le_refl _, fun c t u p d y z => ((r _ _ (.inl ⟨rfl, rfl⟩)).2 c t u p d y z).imp_right (.imp_left fun ⟨k, t, t1, t2, t3, t4, _⟩ => ⟨k, t, t1, t2, t3, t4, .inl (f k t t1 t3)⟩)⟩
theorem Iq.net {y} (I : Iq v Φ X No) (m : Mid U G z v) (n : Mid U G z (pNet G i co v y)) : Iq (pNet G i co v y) Φ X No := by unfold pNet at n ⊢; split; (rw [if_pos ‹_›] at n; exact I.feed Λ m n); exact I
theorem Iq.fin {σ A o} (I : Iq v Φ (some (i, σ, A, o)) No) (m : Mid U G z v) (n : ∀ k, ¬A k) : Iq (pEnd i v) Φ none No := fun j g a => by
  obtain ⟨h, b, e⟩ := at_inv a; obtain ⟨s, p, q, r⟩ := I j h b; have l : Le v (pEnd i v) := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩
  have gd {g : WH L} (e : (g.grp, g.file) = (h.grp, h.file) := by rfl) (x : Gd (pEnd i v) Φ g) : Gd v Φ h := by have := Nx.refl.gd l x; unfold Gd at this ⊢; simp only [Prod.mk.injEq] at e; simpa only [e] using this
  by_cases c : i = j ∧ ¬v.now < h.beat + 7; rotate_left
  · obtain rfl : g = h := by rw [e]; split; split; rfl; exact absurd ⟨‹_›, ‹_›⟩ c; rfl
    exact ⟨⟨s.1, s.2, s.3, s.4, s.5⟩, fun x => p (gd rfl x), nofun, fun τ C u => (r τ C (u.imp_right (.imp_right nofun))).imp_right fun r x => r (gd rfl x)⟩
  obtain ⟨rfl, c⟩ := c; rw [if_pos rfl, if_neg c] at e; subst e; obtain ⟨r1, r2⟩ := r σ A (.inr (.inr ⟨_, rfl⟩))
  have dn (x : Gd v Φ h) (y : ¬σ < stage h.ks) (t u p d) (q : Gp N × Req E) (z) : Gt h.ks t q.2 := (r2 x t u p d q z).resolve_right fun y' => y'.elim (fun ⟨k, _, _, _, _, _, y'⟩ => y'.elim (n k) y) id
  refine ⟨⟨s.1, s.2, fun _ => by dsimp only; omega, s.4, s.5⟩, fun x y => ?_, nofun, fun τ C u => ?_⟩
  · by_cases t : σ < stage h.ks; exact ((q _ _ _ rfl).2.1 (gd rfl x) y).imp_right fun u => Nat.lt_of_le_of_lt u t; exact .inl (all_done (h := h) Λ m b s (gd rfl x) y (dn (gd rfl x) t))
  · rcases u with u | ⟨rfl, rfl, u, o⟩ | ⟨_, ⟨⟩⟩; exact (r _ _ (.inl u)).imp_right fun r x => r (gd rfl x)
    have := (q _ _ _ rfl).2.2 o u.2; have := stage_le (s := h.ks); exact ⟨by show 2 ≤ stage h.ks; omega, fun x t u p d q z => .inl (dn (gd rfl x) (by omega) t u p d q z)⟩
theorem Iq.passed {slow} (c : U.word co) (I : Iq w Φ none No) (m : Mid U G z w) (l : Le (pass G w i h slow co) z) (a : w.hosts[i]? = some h) : Iq (pass G w i h slow co) Φ none No := by
  let Q (v : World L.prog) := ∃ σ, ∃ u : World L.prog, Iq v Φ (some (i, σ, Lf u [], h.on)) No; obtain ⟨σ, J⟩ := I.add Λ m (i := i) (o := h.on) fun g u => by cases a.symm.trans u; exact fun _ => id
  have fd (x) (p : (∀ m q a, x ≠ .rep m q a) ∧ ∀ m, Hnd m x) (v) (m : Mid U G z v) (n : Mid U G z (LedgerRules.HushGames.feed G i co v x)) : Q v → Q (LedgerRules.HushGames.feed G i co v x) := fun ⟨σ, u, I⟩ => ⟨σ, u, I.feed Λ m n fun _ _ => ⟨fun _ _ _ e => absurd e (p.1 _ _ _), fun _ _ _ => p.2 _⟩⟩
  refine pass_rule (Q0 := fun v => Mid U G z v → Iq v Φ (some (i, σ, fun _ => True, h.on)) No) (Q1 := fun _ v => Iq v Φ (some (i, σ, fun _ => True, h.on)) No)
    (Q2 := fun l v => ∃ σ u, Go U G u v ∧ Who G u ∧ KWq U G u ∧ (∀ x ∈ l, u.recs[x.2]? = some x.1) ∧ Iq v Φ (some (i, σ, Lf u l, h.on)) No) (Q3 := Q) (Q4 := Q) (Q5 := Q) (Q6 := Q) (Q7 := fun v => Iq v Φ none No) c m l
    (fun n => ?_) (fun v m n q => (q m).net Λ m n) (fun v _ _ m n q => q.net Λ m n) (fun v m q => ?_) (fun v r x m n ⟨σ, u, a, b, k, d, I⟩ => ?_) (fun v m n ⟨σ, u, _, _, _, _, I⟩ => fd .look ⟨nofun, fun _ => nofun⟩ v m n ⟨σ, u, I⟩)
    (fun v m n q => ?_) (fd _ ⟨nofun, fun _ => nofun⟩) (fd _ ⟨nofun, fun _ => nofun⟩) fun v m ⟨_, _, I⟩ => I.fin Λ m fun _ u => nomatch u.1
  · refine (J _ fun _ _ _ _ => trivial).same Λ m n ?_ ?_ ?_ ?_ <;> unfold pBeg <;> split
    all_goals first | rfl | exact ⟨[], (append_nil _).symm⟩ | exact ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩ | (intro j g u0; obtain ⟨t, u, rfl⟩ := at_inv u0)
    · exact ⟨t, u, by split <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => id, Nat.le_refl _⟩⟩
    · obtain ⟨t, u1, rfl⟩ := at_inv u; exact ⟨t, u1, by split <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => id, by simp⟩⟩
  · obtain ⟨σ, J⟩ := q.add Λ m (i := i) fun g u => ((q i g u).2.2.1 _ _ _ rfl).1
    exact ⟨σ, v, .refl, m.who, (mid_kw Λ m).1, fun x u => mem_zipIdx_iff_getElem?.1 u, J _ fun k r p b => ⟨mem_map.2 ⟨(r, k), mem_zipIdx_iff_getElem?.2 p, rfl⟩, fun _ u => by cases p.symm.trans u; exact b⟩⟩
  · have e := d x mem_cons_self; exact ⟨σ, u, go_rep c b e a, b, k, fun y t => d y (mem_cons_of_mem _ t), I.rep Λ c m n a.1.le e (k.recs _ (mem_of_getElem? e)) b a⟩
  · unfold pOld at n ⊢; split; exact q; rw [if_neg ‹_›] at n; exact fd .stale ⟨nofun, fun _ => nofun⟩ v m n q
omit Λ in
theorem Opq.put {j m q A} (n : j ≠ i) (x : Opq w j m q A) : Opq (put w i h) j m q A := let ⟨k, r, p, q⟩ := x; ⟨k, r, by simp [LedgerRules.HushGames.put, p, q.1.1, n], q⟩
theorem Iq.booted {own grp born upto src adv ro on} (I : Iq w Φ none No) (m : Mid U G z w) (n : Mid U G z v) (a : move G w (.boot i own grp born upto src adv ro on co) = some v) : Iq v Φ none No := by
  have l := (Prim.boot (U := U) a).le; obtain ⟨h, old, tok, os, c, b, fl, fd, li, e, e1, e2, e3, ki, q, ⟨ff, -⟩, fi⟩ := boot_k Λ a (mid_kw Λ m).1; have lt := (List.getElem?_eq_some_iff.1 (put_at (E := G) (h := h) li).1).1
  obtain ⟨g, d⟩ := close_cl (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := os) lt; have em := close_em (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := os) lt
  rw [← e] at d em; have lv := d.lv; simp only [Host.lv, Prod.mk.injEq] at lv; obtain ⟨_, er, -⟩ := em.recs; intro j t u
  by_cases x : j = i; rotate_left; exact I.oth Λ m n l d.rest.2.2 (by rw [← put_inv (h := h) li x, ← d.oth j x]; exact u) fun _ _ _ u => ((u.resolve_right id).put x).app er
  subst x; cases d.new.symm.trans u; have st := lv.2.1.trans e1; have gg : g.g G = h.g G := by unfold HushGames.Host.g; rw [lv.1.2.1]
  refine ⟨⟨?_, ?_, by omega, ?_, ?_⟩, fun _ _ => .inr (by omega), nofun, fun σ A u => ?_⟩
  all_goals try unfold Pnd
  all_goals unfold HushGames.Host.ks; rw [st]; simp only [e2, gg, lv]
  · exact fun _ _ _ _ => ⟨nofun, nofun⟩
  · intro _ _ u; cases x : KS.got _ true; rfl; have := mapM_some.1 (show (KS.got _ true).isSome by rw [x]; rfl); rcases ki.cases with y | ⟨γ, y⟩
    · have z := (ki.one y).cfg.1; rw [e1] at z; exact nomatch this 0 (by simp [show c.grp = none from z])
    · have z := (ki.gr y).1.n.1; rw [e1] at z; have wf := grp_wf Λ.wf (g_mem y); exact nomatch this 0 (mem_range.2 (Nat.lt_of_lt_of_eq (by omega) z.symm))
  · exact fun o γ y => (fi γ y).imp (fun a f => let ⟨r, p, q⟩ := a f; ⟨r, p, key_mono Λ.A (mid_kw Λ m).2 (mid_kw Λ n).2 (le_ap l) (g_mem y) q.1, q.2⟩) fun a f => ⟨a f o, by rw [ff (a f o)]; nofun⟩
  · nofun
  · rcases u with ⟨rfl, rfl⟩ | ⟨_, _, u, _⟩ | ⟨_, ⟨⟩⟩; rotate_left; omega
    refine ⟨Nat.zero_le _, fun _ t _ _ _ ⟨_, y⟩ ⟨r1, r2, r3⟩ => .inr (.inl (em_op (id := 0) em ((q.mem (by cases y <;> first | rfl | exact r3.elim)).2 ?_) (.inl trivial)))⟩
    cases r1; cases y <;> dsimp only at r3 ⊢ <;> try exact r3.elim
    · rw [if_pos r3.1]; exact ⟨_, mem_cons_self, mem_map.2 ⟨_, mem_range.2 r3.2, by rw [show t = 0 by have := r3.1; dsimp only at *; omega]; rfl⟩⟩
    · rw [if_neg r3.1, if_pos (show fd = true from r3.2.1)]; exact ⟨.leaf t, mem_map_of_mem (mem_range.2 r2), mem_cons_self⟩
    · obtain ⟨_, x, -⟩ := Option.bind_eq_some_iff.1 r3.2.2.2; have := got_some.1 (Option.isSome_iff_exists.2 ⟨_, x⟩) t r2; cases this
    · obtain rfl : fl = _ := r3.2; rw [if_neg r3.1, if_neg fun x => nomatch ff x]; exact ⟨.enrol t _, by simpa [toAll] using r2, mem_cons_self⟩
theorem Iq.moved {x} (I : Iq w Φ none No) (c : U.word x.co) (a : move G w x = some v) (m : Mid U G z w) (n : Mid U G z v) : Iq v Φ none No := by
  have l := n.le; have sf {u : World L.prog} (a : w.now ≤ u.now := by exact Nat.le_refl _) (b : u.recs = w.recs := by rfl) (c : u.chains = w.chains := by rfl) (d : u.snaps = w.snaps := by rfl) (e : w.acts <+: u.acts := by exact List.prefix_rfl) : Le w u :=
    ⟨a, c ▸ prefix_rfl, d ▸ fun _ => id, e, fun _ r h => ⟨r, b ▸ h, .refl r⟩⟩
  cases x
  case boot => exact I.booted Λ m n a
  case act =>
    obtain ⟨h, _, _, _, u, b, g, -, e, rfl⟩ := act_inv (U := U) a; have mu := m.go g ((feed_fm ..).le.trans l)
    refine Iq.feed Λ (by rcases e with rfl | rfl; exact I; exact I.same Λ m mu g.1.le) mu n fun t y => ⟨nofun, fun j o p _ _ _ _ f => ?_⟩
    obtain rfl : h = t := by rcases e with rfl | rfl <;> exact Option.some.inj (b.symm.trans y)
    cases f; split; exact .inr (mem_filter.2 ⟨o, p⟩); exact .inl rfl
  all_goals simp only [LedgerRules.HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at a
  case image i _ =>
    obtain ⟨s, x, rfl⟩ := a; have li := of_decide_eq_true (Option.filter_eq_some_iff.1 x).2; intro j t u
    by_cases x : j = i; rotate_left; exact I.oth Λ m n put_le (fun _ => id) (put_inv li x ▸ u) fun _ _ _ u => (u.resolve_right id).put x
    subst x; cases (put_at (E := G) li).1.symm.trans u
    exact ⟨⟨nofun, (absurd rfl ·), nofun, (absurd rfl ·), fun _ _ _ => (absurd rfl ·)⟩, fun _ _ => .inr (Nat.zero_le _), nofun, fun _ _ u => ⟨by rcases u with u | u | ⟨_, ⟨⟩⟩; omega; exact absurd rfl u.2.2.2, fun _ => nofun⟩⟩
  case mine =>
    obtain ⟨c, _, _, _, _, _, rfl⟩ := a; have e := (mine_e (E := G) (w := w) (c := c) (b := ‹_›)).1
    refine I.same Λ m n ⟨by simp [e], by simp [e], by simp [e], by simp [e], fun _ r h => ⟨r, by simp [e, h], .refl r⟩⟩ (fun j g u => ?_) ⟨[], by simp [e]⟩ (by simp [e])
    rw [mine_hosts] at u; obtain ⟨h, u1, rfl⟩ := map_inv u; refine ⟨h, u1, ?_⟩; unfold mineH; dsimp only; split; exact ⟨rfl, .refl⟩; split <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => id, Nat.zero_le _⟩
  case pass => obtain ⟨_, x, rfl⟩ := a; exact I.passed Λ c m l x
  case press => subst a; exact I.ans Λ m n
  case lose =>
    obtain ⟨_, rfl⟩ := a; refine I.soft Λ m n sf fun j g u => ?_; obtain ⟨h, u1, rfl⟩ := map_inv u; refine ⟨h, u1, ?_⟩; split
    exact ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl⟩, nofun, Nat.zero_le _⟩, (absurd rfl ·), nofun⟩
    exact ⟨rfl, .refl, fun _ y t e => mem_filter.2 ⟨t, by grind⟩, fun _ _ _ _ _ _ _ => .inl⟩
  case wait => subst a; exact I.same Λ m n (sf (Nat.le_add_right ..))
  case new => obtain ⟨_, rfl⟩ := a; exact I.same Λ m n (sf (e := prefix_append ..))
  case mean => obtain ⟨_, _, rfl⟩ := a; exact I.same Λ m n sf
  case lie => subst a; exact I.same Λ m n ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, recs_app⟩ (r := ⟨_, rfl⟩)
  case drop =>
    obtain ⟨_, _, rfl⟩ := a; have mu := m.go (Go.refl.soft _ (o := by rw [map_map]; exact map_congr_left fun _ _ => arms_e fun _ => by split <;> rfl)) ((feed_fm ..).le.trans l)
    exact (I.same Λ m mu sf fun _ _ a => let ⟨h, x, e⟩ := map_inv a; ⟨h, x, e ▸ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => id, Nat.le_refl _⟩⟩).feed Λ mu n
  case reply => obtain ⟨_, u, r, x, _, y, _, t, rfl⟩ := a; exact I.feed Λ m n fun _ u' => by cases u.symm.trans u'; exact ⟨fun _ _ _ e => by cases e; exact .inl ⟨r, mem_of_getElem? x, rfl, y, by simpa using t.1.1⟩, fun _ _ _ => nofun⟩
  case forge => obtain ⟨_, u, _, t, rfl⟩ := a; exact I.feed Λ m n fun _ u' => by cases u.symm.trans u'; exact ⟨fun _ _ _ e => by cases e; exact .inr ⟨t.1.1, by simpa using t.1.2, t.2⟩, fun _ _ _ => nofun⟩
  case net => obtain ⟨y, rfl⟩ := a; exact I.feed Λ m n
  all_goals subst a; exact I.feed Λ m n
theorem play_iq (p : Play U G w) : Iq w Φ none No := p.mv (I := fun w => Iq w Φ none No) (fun _ _ a => nomatch a) (fun w a I j h b => let ⟨s, p, _, r⟩ := I j h b
    have l : Le w { w with alarm := a } := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩
    ⟨⟨s.1, s.2, s.3, s.4, s.5⟩, fun x => p (Nx.refl.gd l x), nofun, fun σ A u => (r σ A u).imp_right fun r x => r (Nx.refl.gd l x)⟩) fun _ _ _ _ _ i c a m n _ => i.moved Λ c a m n
end LedgerRules.ConsentProgram
