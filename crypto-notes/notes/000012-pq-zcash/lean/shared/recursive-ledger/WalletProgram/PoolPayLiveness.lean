import WalletProgram.PoolPaymentDebt
/-! Liveness of pool payments: the moves and the clause. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {O : Owe E Y} {κ : Nat × Option Nat × Nat → Y.K} {w v z : World P} {h g : Host P} {a b : Arm N} {i : Nat} {co : N.I}
attribute [local irreducible] close feed emit answer pass mine
theorem nl {α} {p : α → Prop} : ∀ r ∈ ([] : List α), p r := nofun
theorem boot_arm {own grp born upto src adv ro on} (h : move E w (.boot i own grp born upto src adv ro on co) = some v) : ∃ g old tok os, i ≤ w.hosts.length ∧ g.armed = [] ∧ v = close E (put w i g) i co g old tok os := by
  simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, grd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, g, rfl⟩ := h; exact ⟨_, _, _, _, g.1.1, by rfl, rfl⟩
theorem emits_none : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → h.armed = [] → ∀ g, (os.foldl (emit E i co) w).hosts[i]? = some g → g.armed = []
  | [], _, _, x, e, _, y => Option.some.inj (x.symm.trans y) ▸ e | o :: os, _, _, x, e, g, y => let ⟨_, _, _, a, b, _⟩ := emit_xt (E := E) (co := co) (o := o) x; emits_none os a.new (by simp [b, e]) g y
def Lb (w : World P) : Prop := ∀ r ∈ w.recs, r.back = false → r.lie = false
theorem Lb.emits : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → Lb w → Lb (os.foldl (emit E i co) w)
  | [], _, _, _, e => e | o :: os, _, _, x, e => by
    obtain ⟨_, _, _, a, -, -, b, -⟩ := emit_xt (E := E) (co := co) (o := o) x; refine Lb.emits os a.new ?_; unfold Lb; cases o
    case ask => obtain ⟨r, b, c, -⟩ := b; rw [b]; exact fun t m => (mem_append.1 m).elim (e t) fun m _ => mem_singleton.1 m ▸ c.2.2.2.2.2.2.1
    all_goals rw [b.1]; exact e
theorem Lb.close {old tok os} (e : Lb w) (l : i < w.hosts.length) : Lb (close E w i co h old tok os) := by
  obtain ⟨_, _, _, _, -, c⟩ := close_def (E := E) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := os); rw [c]; exact Lb.emits os (getElem?_set_self l) e
theorem Lb.feed {x} (e : Lb w) : Lb (feed E i co w x) := by unfold LedgerRules.HushGames.feed; split; exact e; exact e.close (List.getElem?_eq_some_iff.1 ‹_›).1
theorem Lb.answer {k no} (e : Lb w) : Lb (answer E w k co no) := by
  unfold Lb; rcases (answer_eq (E := E) (w := w) (k := k) (co := co) (no := no)).2.2.2 with ⟨b, -⟩ | ⟨r, _, _, _, _, y, _, b⟩ <;> rw [b]; exact e
  exact fun t m => (mem_or_eq_of_mem_set m).elim (e t) (· ▸ e r (mem_of_getElem? y))
theorem Lb.put (e : Lb w) : Lb (put w i h) := fun t m => by obtain ⟨r, m', rfl⟩ := mem_map.1 m; split; nofun; exact e r m'
theorem Play.lb (p : Play U E w) : Lb w := p.mv nl (fun _ _ => id) fun w x v z _ e c a m m' _ => by
  cases x
  case boot => obtain ⟨g, _, _, _, t, -, rfl⟩ := boot_arm a; exact e.put.close (List.getElem?_eq_some_iff.1 (put_at (E := E) (h := g) t).1).1
  all_goals simp only [LedgerRules.HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true, decide_eq_true_eq] at a
  case act => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := a; exact Lb.feed (by split <;> exact e)
  case image => obtain ⟨_, _, rfl⟩ := a; exact e.put
  case mine => obtain ⟨_, _, _, _, _, _, rfl⟩ := a; unfold Lb; rw [mine_e.1.2.2.2.2.2.2.2.2]; exact e
  case pass =>
    obtain ⟨_, _, rfl⟩ := a; have n {v : World P} {i co y} (e : Lb v) : Lb (pNet E i co v y) := by unfold pNet; split; exact e.feed; exact e
    refine pass_rule (Q0 := Lb) (Q1 := fun _ => Lb) (Q2 := fun _ => Lb) (Q3 := Lb) (Q4 := Lb) (Q5 := Lb) (Q6 := Lb) (Q7 := Lb) c m m'.le (by unfold pBeg; split <;> exact e) (fun _ _ _ => n) (fun _ _ _ _ _ => n) (fun _ _ => id) (fun v _ x _ _ e => ?_)
      (fun _ _ _ => Lb.feed) (fun _ _ _ e => by unfold pOld; split; exact e; exact e.feed) (fun _ _ _ => Lb.feed) (fun _ _ _ => Lb.feed) fun _ _ e => by unfold Lb pEnd World.at; exact e
    unfold pRep; split; exact e; split; exact e; refine Lb.feed fun t u y => ?_
    obtain ⟨j, u⟩ := mem_iff_getElem?.1 u; simp only [pBack, getElem?_modify] at u; obtain ⟨s, u', rfl⟩ := Option.map_eq_some_iff.1 u; split at y; cases y; rw [if_neg ‹_›]; exact e.answer s (mem_of_getElem? u') y
  case press => subst a; exact e.answer
  case lie => subst a; exact fun t m => (mem_append.1 m).elim (e t) fun m => fun e => by cases mem_singleton.1 m; cases e
  case lose | new => obtain ⟨_, rfl⟩ := a; exact e
  case wait => subst a; exact e
  case mean => obtain ⟨_, _, rfl⟩ := a; exact e
  case drop => obtain ⟨_, _, rfl⟩ := a; exact Lb.feed e
  case reply => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := a; exact e.feed
  case forge => obtain ⟨_, _, _, _, rfl⟩ := a; exact e.feed
  case net => obtain ⟨_, rfl⟩ := a; exact e.feed
  all_goals subst a; exact e.feed
theorem J0.close {old tok os} (J : J0 O w) (a : w.hosts[i]? = some g) (o : (h.own, h.grp) = (g.own, g.grp)) (e : h.armed = []) : J0 O (close E w i co h old tok os) := by
  have fm := close_fm (E := E) (co := co) (old := old) (tok := tok) (os := os) a o; have il := (List.getElem?_eq_some_iff.1 a).1; obtain ⟨_, f⟩ := close_cl (E := E) (co := co) (h := h) (old := old) (tok := tok) (os := os) il
  obtain ⟨lo, pb, sd, al, -, c⟩ := close_def (E := E) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := os); dsimp only at c
  have q := pre_eq (w := w) (π := (·.armed.length)) (h := h) (old := old) (l := lo) (b := fun _ _ => length_map ..); generalize pre2 .. = g1 at c q; generalize hg : ({ g1 with ln.pub := pb, ln.said := sd } : Host P) = g0 at c
  have a0 : ({ w with hosts := w.hosts.set i g0, alarm := al } : World P).hosts[i]? = some g0 := getElem?_set_self il
  obtain ⟨_, l, t⟩ := emits_xt (E := E) (co := co) os a0; have rc : (LedgerRules.HushGames.close E w i co h old tok os).recs = w.recs ++ l := c ▸ t.recs
  refine J.map fm.le (fm.same.2.2.1 ▸ Nat.le_refl _) fun j g u => ?_; by_cases ji : j = i
  · subst ji; rw [c] at u; exact .inl (emits_none os a0 (by subst hg; simpa [e] using q) g u ▸ nl)
  exact .inr ⟨g, id, f.oth j ji ▸ u, rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩, fun b d k bk _ _ s y o => .inr ⟨bk, y.app fm.le rc (fun r q => ⟨(t.nw r q).1, fun s => ji (s.2.1.symm.trans (t.nw r q).2.1)⟩) (f.rest.1 ▸ id) (f.rest.2.1 ▸ Nat.le_refl _),
    o.to fm.le fm.same.2.2.1 rfl s rfl ⟨Nat.le_refl _, o.num.2.2.1⟩ ⟨fun _ t => t, rfl, rfl, Nat.le_refl _⟩ fun _ _ t => t⟩⟩
theorem le_of {t} (n : w.now ≤ v.now := by exact Nat.le_refl _) (a : w.acts <+: v.acts := by exact prefix_rfl) (r : v.recs = w.recs ++ t := by exact (append_nil _).symm) (e : v.chains = w.chains ∧ v.snaps = w.snaps := by exact ⟨rfl, rfl⟩) : Le w v :=
  ⟨n, e.1 ▸ prefix_rfl, e.2 ▸ fun _ t => t, a, r ▸ recs_app⟩
theorem J0.tell {l id x} (J : J0 O w) : J0 O (tell E { w with acts := w.acts ++ l } id x) := J.soft (le_of (a := prefix_append ..)) rfl rfl (append_nil _).symm nl (subset_append_right ..) fun _ => count_le_count_cons
theorem J0.moved {x} (G : Gl O κ z) (J : J0 O w) (I : Ih E Y κ w) (c : U.word x.co) (a : move E w x = some v) (m : Mid U E z w) (m' : Mid U E z v) (gd : Good E O.tk w x) (lb : Lb w) : J0 O v := by
  have l := m'.le
  cases x
  case boot => obtain ⟨g, _, _, _, t, e, rfl⟩ := boot_arm a; exact (J.put (s := g) t (e ▸ nl)).close (h := g) (put_at (E := E) (h := g) t).1 rfl e
  all_goals simp only [LedgerRules.HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true, decide_eq_true_eq] at a
  case act i y sure co =>
    obtain ⟨g, u, x, e, _, t, _, t', rfl⟩ := a; have nr := gd.1; have gd := fun s => gd.2 g x u s e; dsimp only at gd; simp only [Bool.and_eq_true] at gd; generalize hu : (if y.isRight = true ∧ sure = true then w else _) = w' at *
    have s : J0 O w' ∧ Ih E Y κ w' ∧ Go U E w w' ∧ (w'.hosts = w.hosts ∧ w'.recs = w.recs ∧ w'.chains = w.chains ∧ w'.now = w.now) ∧ w'.acts[y.getRight?.getD w.acts.length]? = some x := by
      subst hu; split; exact ⟨J, I, .refl, ⟨rfl, rfl, rfl, rfl⟩, by cases y <;> simp_all⟩
      exact ⟨J.tell, I.same _, ((Go.refl (U := U) (E := E)).soft { w with acts := w.acts ++ y.getLeft?.toList } (st_new fun s m => by cases y <;> simp at m; cases e; exact m ▸ t.1.2) (c := prefix_append ..)).soft _, ⟨rfl, rfl, rfl, rfl⟩, by cases y <;> simp_all [LedgerRules.HushGames.tell]⟩
    refine Jw.feed G s.1 s.2.1 (m.go s.2.2.1 ((feed_fm ..).le.trans l)) m' c (fun _ _ _ _ e => by cases e) (fun _ q => ?_) (fun g u _ _ _ _ _ _ => s.2.2.2.1.2.2.2 ▸ nr g (s.2.2.2.1.1 ▸ u)) (fun _ _ => rfl) (fun _ _ _ _ _ q r j => ?_) (fun _ _ _ _ _ _ _ _ _ _ n => absurd rfl (n _ _ _ _)) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u => u.x0
    · cases u.symm.trans (s.2.2.2.1.1 ▸ q); refine ⟨s.2.2.2.2, ?_, t.1.1, fun j n => ?_⟩
      · have := t.2; unfold Host.accs shared Grp.key World.joined at this ⊢; rwa [s.2.2.2.1.2.1]
      · simp only [World.asked, World.chain, s.2.2.2.1] at n t' ⊢; cases y
        · simp only [any_eq_false, Bool.and_eq_true, beq_iff_eq]; exact fun r s f => by have := (m.who r s).1 f.1.1; simp at f; omega
        · simp only [Sum.isLeft, Bool.false_or, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, all_eq_true, Bool.not_eq_true'] at t'; obtain ⟨s, -, ⟨⟨-, j'⟩, -⟩, k⟩ := t'; exact (k j (j' ▸ n)).1
    cases j; cases u.symm.trans (s.2.2.2.1.1 ▸ q); exact ⟨s.2.2.2.2, t.1.1, gd r, fun o => by split <;> simp [o, Host.who, Host.g, r.1], fun _ _ _ _ _ _ _ => rfl⟩
  case image => obtain ⟨s, x, rfl⟩ := a; exact J.put (of_decide_eq_true (Option.filter_eq_some_iff.1 x).2) fun b m => by obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl
  case mine => obtain ⟨_, x, _, _, _, _, rfl⟩ := a; exact J.mined (m.cx G.f G.q Y.wt) ((m'.cx G.f G.q Y.wt).ch _ (by simp [mine_e.1.2.1])) (mem_of_find?_eq_some x) (G.hb w m).2
  case pass => obtain ⟨_, x, rfl⟩ := a; exact Jw.pass G c J I m l x
  case press => subst a; exact J.answer c (G.hb w m).2
  case lose =>
    obtain ⟨_, rfl⟩ := a; refine J.map le_of (Nat.le_refl _) fun j g u => ?_; obtain ⟨h, x, rfl⟩ := map_inv u; split; exact .inl fun b m => by obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl
    exact .inr ⟨h, id, x, rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩, fun a d k bk _ _ _ y ⟨a, b, c, d, e, f, g⟩ => .inr ⟨bk, ⟨y.r0, y.rx, y.dev, y.act⟩, a, b, c, d, e, f, g⟩⟩
  case wait => subst a; exact J.soft (le_of (Nat.le_add_right ..)) rfl rfl (append_nil _).symm nl (fun _ t => t) fun _ => Nat.le_refl _
  case new => obtain ⟨_, rfl⟩ := a; exact J.soft (le_of (a := prefix_append ..)) rfl rfl (append_nil _).symm nl (fun _ t => t) fun _ => Nat.le_refl _
  case mean => obtain ⟨_, _, rfl⟩ := a; exact J.soft le_of rfl rfl (append_nil _).symm nl (subset_append_right ..) fun _ => count_le_count_cons
  case lie => subst a; exact J.soft (le_of (r := rfl)) rfl rfl rfl (by simp) (fun _ t => t) fun _ => Nat.le_refl _
  case drop i n co =>
    obtain ⟨_, _, rfl⟩ := a; refine J0.feed G (J.map le_of (Nat.le_refl _) fun j g u => ?_) (I.same _ (a := fun _ _ a => let ⟨h, x, e⟩ := map_inv a; ⟨h, x, e ▸ ⟨rfl, ⟨rfl, rfl⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, fun t => t⟩⟩))
      (m.go (Go.refl.soft _ (o := by rw [map_map]; exact map_congr_left fun _ _ => arms_e fun _ => by split <;> rfl)) ((feed_fm ..).le.trans l)) m' c (fun _ u ⟨_, s, t⟩ => by
        obtain ⟨h, x, rfl⟩ := map_inv u; obtain ⟨b, s', rfl⟩ := mem_map.1 s; exact gd.2 h x ⟨b, s', by split at t; cases t.2; exact t⟩) (fun _ _ _ _ e => by cases e) (fun _ _ => trivial) fun _ _ _ _ _ n _ => ⟨fun e => n (e ▸ rfl), _, (m.fin.ins.le m.le).act _ _ (getElem?_eq_getElem gd.1)⟩
    obtain ⟨h, x, rfl⟩ := map_inv u; refine .inr ⟨h, _, x, rfl, rfl, fun _ => by split <;> simp, fun a d k bk _ _ t y o => ?_⟩; split; exact .inl fun _ e => by cases e
    rename_i n; rw [if_neg n] at t; exact .inr ⟨bk, y.app le_of (append_nil _).symm nl (fun q => mem_filter.2 ⟨q, by simpa [← o.arm.1] using fun _ => by simpa using n⟩) (Nat.le_refl _), o.same (by exact le_of) (by rfl) t⟩
  case reply k _ =>
    obtain ⟨_, u0, r, x, y, e, _, t, rfl⟩ := a; refine J.feed G I m m' c gd (fun _ _ _ _ e => by cases e) (fun _ u' => by cases u0.symm.trans u'; exact .inl ⟨r, mem_of_getElem? x, rfl, e, by simpa using t.1.1⟩) fun _ d j _ u _ _ => ?_; cases y; rotate_left; exact sig_of (mem_of_getElem? x) (by simp [e])
    have t1 := t.1.2; simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at t1
    refine ⟨r, mem_of_getElem? x, lb r (mem_of_getElem? x) t1.2, rfl, fun p q => ?_⟩; cases u.rx k r x ⟨q, t1.1, t1.2, .inl p⟩; obtain ⟨_, s, -, -, s'⟩ := u.r0; cases x.symm.trans s; simp [e] at s'
  case forge => obtain ⟨g, x, _, t, rfl⟩ := a; exact J.feed G I m m' c gd (fun _ _ _ _ e => by cases e) (fun _ u' => by cases x.symm.trans u'; exact .inr ⟨t.1.1, by simpa using t.1.2, t.2⟩) fun _ _ _ _ _ _ n => by simp [n g x] at t
  case net => obtain ⟨y, rfl⟩ := a; exact J.feed G I m m' c gd (fun _ _ _ _ e => by cases e; exact y) fun _ _ => y
  all_goals subst a; exact J.feed G I m m' c gd
/-- liveness of pool payments of single accounts: the first form within a = P.bound.1 fair blocks, then one every 2a/3 (liveD), at a rising fee -/
theorem live_pay [Nonempty Y.K] {C} (f : E.wf = true) (q : U.Uq) (ky : ∀ w, Play U E w → KeyedL E w Y.key) (hb : ∀ z v, PlayOn U E C z → Mid U E z v → .consent ∉ v.alarm ∧ ∀ h ∈ v.hosts, O.Base v h)
    (gd : ∀ κ w x v z, PlayOn U E C w → PlayOn U E C z → C w x → move E w x = some v → U.word x.co → Mid U E z w → Mid U E z v → Kf Y κ z → Ih E Y κ w → Good E O.tk w x) (p : PlayOn U E C w) (ld : Leads w Y.Fine)
    (m : h ∈ w.hosts) (s : h.grp = none) (e : h.ln.edit = false) (u : a ∈ h.armed) (tk : O.tk a.id) (pl : Pool w a.id) (ca : ∀ e ∈ a.owe, O.calm e) : liveD E w h a := by
  obtain ⟨κ, k⟩ := (ky w p.play).fn ld
  have J : J0 O w := by
    clear m pl ld; induction p with
    | nil => nofun
    | @cons w x z p c t hs i =>
      have pz := p.cons c t hs; obtain ⟨v, al, mv, rfl, m0, m1⟩ := step_mid p.play t hs; have k0 : Kf Y κ w := k.le m0.le; have I := p.play.ih f q (fun w p => (ky w p).1) k0
      exact ((i k0).moved ⟨f, q, k, fun v => hb _ v pz⟩ I hs.co mv m0 m1 (gd κ w x v _ p pz c mv hs.co m0 m1 k I) p.play.lb).soft le_of rfl rfl (append_nil _).symm nl (fun _ t => t) fun _ => Nat.le_refl _
  obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; intro en o ab l; rcases J j h m s e a.id tk with y | ⟨b, d, _, _, t, -, y⟩
  · obtain ⟨_, _, _, pl⟩ := pl; rcases y a u rfl en o with ⟨_, y, z⟩ | y | y | y; cases pl.symm.trans y; exact absurd rfl (z _ _ _); exact absurd (ca en o) y; omega
    exact absurd (by simpa [Host.kn] using (Bool.and_eq_true_iff.1 ab).1) y
  · cases y.the.2 a u t.symm; have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right ..) y.num.2.2.2); unfold lim at this; omega
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.live_pay
