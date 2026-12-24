import WalletProgram.ScreenPass
/-! Liveness of the screen: the moves, the clause; ready means on. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {κ : Nat × Option Nat × Nat → Y.K} {w v z : World P} {b : Chain N} {h g h0 : Host P} {n n0 k i : Nat} {co : N.I}
attribute [local irreducible] close feed emit answer pass
theorem act_inv {a sure} (m : move E w (.act i a sure co) = some v) : ∃ h id x l u, w.hosts[i]? = some h ∧ Go U E w u ∧ u.acts[id]? = some x ∧ (u = w ∨ u = tell E { w with acts := w.acts ++ l } id x) ∧
    v = feed E i co u (.act id x (a.isRight || !sure) (if N.fixed then h.on.filter (h.who E · |>.isSome) else [])) := by
  simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, grd, Bool.and_eq_true] at m; obtain ⟨g, u, x, e, _, y, _, -, rfl⟩ := m
  refine ⟨g, _, x, a.getLeft?.toList, _, u, ?_, ?_, ?_, rfl⟩ <;> split
  exact .refl; exact ((Go.refl (U := U) (E := E)).soft { w with acts := w.acts ++ a.getLeft?.toList } (st_new fun t m => by cases a <;> simp at m; cases e; exact m ▸ y.1.2) (c := prefix_append ..)).soft _
  · cases a <;> simp_all
  · cases a <;> simp_all [tell]
  exact .inl rfl; exact .inr rfl
theorem map_inv {l : List (Host P)} {f : Host P → Host P} {j : Nat} (m : (l.map f)[j]? = some g) : ∃ h, l[j]? = some h ∧ g = f h := by rw [getElem?_map] at m; obtain ⟨h, a, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨h, a, rfl⟩
variable (E w) in
def mineH (c : Chain N) (b : N.Blk) (h : Host P) : Host P := let d := b :: c
  if weight d < weight w.best then h else if tipOf c != tipOf w.best then h.quit else let fast : Bool := h.passes < N.pace
      let sp := (h.accs E w).flatMap fun k => spentIn k.1 0 c b
      { h.arms fun a => if N.row c.length != N.row d.length || sp.any fun x => h.ln.know.all (fun y => y.2 != x || y.1 == a.id || h.ln.stop.contains y.1) ||
          (w.first x).any fun u => (a.tx.bind w.first).any fun v => (P.ins u.1.q).any (P.ins v.1.q).contains then { a with owe := none } else { a with t0 := a.t0 + fast.toNat }
        with fair := if fast || !h.able E w then h.fair else min (h.fair + 1) (need P d.length), passes := 0 }
theorem mine_hosts {c b} : (mine E w c b).hosts = w.hosts.map (mineH E w c b) := by simp only [mine, ring_def]; rfl
theorem put_inv {j} (l : i ≤ w.hosts.length) (n : j ≠ i) : (put w i h).hosts[j]? = w.hosts[j]? := by
  simp only [put]; split; simp [getElem?_set, n.symm]; rw [getElem?_append]; split; rfl; rw [getElem?_eq_none (by simp; omega), getElem?_eq_none (by omega)]
theorem off_not (f : E.wf = true) (e : h.on = []) : h.able E w = false := by
  unfold Host.able; cases x : h.g E; simp [e]; rename_i G; have : G ∈ E.grps := let ⟨_, _, z⟩ := Option.bind_eq_some_iff.1 x; mem_of_getElem? z
  simp only [Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have := f.2 G this; simp [e]; omega
theorem Ih.same (I : Ih E Y κ w) (v) (s : w.now ≤ v.now ∧ v.chains = w.chains ∧ v.best = w.best ∧ v.snaps = w.snaps ∧ v.files = w.files := by exact ⟨Nat.le_refl _, rfl, rfl, rfl, rfl⟩)
    (a : ∀ (j : Nat) g, v.hosts[j]? = some g → ∃ h, w.hosts[j]? = some h ∧ Wk h g := by exact fun _ g a => ⟨g, a, .refl⟩) : Ih E Y κ v := by unfold Ih; rw [s.2.2.1]; exact I.wk s a fun _ _ _ _ => Ho.wk
theorem Ih.new (I : Ih E Y κ w) (s : v.now = w.now ∧ v.chains = w.chains ∧ v.best = w.best) (sn : ∀ x, x ∈ v.snaps → x ∈ w.snaps ∨ x = g) (sb : w.snaps ⊆ v.snaps) (fl : ∀ x ∈ v.files, x ∈ w.files ∨ x ∈ (P.disk g.st).1)
    (o : ∀ j, j ≠ i → v.hosts[j]? = w.hosts[j]?) (a : v.hosts[i]? = some g) (p : Bs E Y w g) (u : g.fair < need P w.best.length ∧ g.passes = 0 ∧ Cu Y g ∧ ∃ s ∈ v.snaps, s.st = g.st) (r : g.ln.edit = false → ∃ n, Pot Y κ w g n) : Ih E Y κ v := by
  have c : w.chains ⊆ v.chains := s.2.1 ▸ fun _ => id
  have t := Nat.le_of_eq s.1.symm; obtain ⟨o1, o2⟩ := I.old c t (s.2.2 ▸ Nat.le_refl _); have bs {h} (p : Bs E Y w h) : Bs E Y v h := p.to c t rfl (by rw [s.1, s.2.2]; exact p.num)
  refine ⟨fun x m => (fl x m).elim (o1 x) (Y.disk (bs p).v x), fun x m => (sn x m).elim (o2 x) (· ▸ ⟨bs p, fun e => (r e).imp fun _ y => y.to c t rfl y.num⟩), fun j x m => ?_⟩
  unfold Un Sole; rw [s.2.1, s.2.2]; by_cases e : j = i
  · subst e; cases a.symm.trans m; exact ⟨bs p, ⟨by omega, u.2.2.2⟩, fun e => (r e).imp fun _ y => ⟨y.to c t rfl y.num, by omega, u.2.2.1, by omega⟩⟩
  · obtain ⟨x, y, k⟩ := I.hosts j x (o j e ▸ m); exact ⟨bs x, ⟨y.1, y.2.imp fun _ => .imp_left (sb ·)⟩, fun e => (k e).imp fun _ y => ⟨y.1.to c t rfl y.1.num, y.2⟩⟩
theorem need_pos (Y : Sync U) {l} : 2 ≤ need P l := Nat.le_trans Y.par.1 (Nat.le_add_right ..)
variable (f : E.wf = true) (q : U.Uq) (kf : Kf Y κ z)
include f q
theorem Ih.mined {c x} (I : Ih E Y κ w) (m : Mid U E z w) (m' : Mid U E z (mine E w c x)) (mc : c ∈ w.chains) (ky : ∀ h ∈ w.hosts, h.able E w = true → N.pace ≤ h.passes → (Y.key h.st).isSome) : Ih E Y κ (mine E w c x) := by
  obtain ⟨⟨e1, e2, e3, e4, e5, -⟩, -⟩ := mine_e (E := E) (w := w) (c := c) (b := x); have cx := m.cx f q Y.wt; have d := (m'.cx f q Y.wt).ch (x :: c) (by simp [e2]); have ub := cx.ch _ cx.best
  have w1 := Y.wt d ub; have w2 := Y.wt ub d; have lc := cx.long c mc; have np := need_pos Y (l := w.best.length); simp only [length_cons] at w1 w2
  have bl : (mine E w c x).best.length = max w.best.length (c.length + 1) := by rw [e3]; split <;> (try simp only [length_cons]) <;> omega
  have nm := need_mono (P := P) (show w.best.length ≤ (mine E w c x).best.length by omega)
  refine I.map (e2 ▸ subset_append_left ..) (Nat.le_of_eq e1.symm) (by omega) ⟨e4, e5⟩ fun j g a => ?_
  rw [mine_hosts] at a; replace a := map_inv a; obtain ⟨h, a, rfl⟩ := a; unfold mineH; dsimp only; refine ⟨h, a, by (repeat' split) <;> rfl, fun bs un => ?_⟩; have := bs.num; rw [e1]; split
  · have e : (mine E w c x).best = w.best := by rw [e3, if_neg (by omega)]
    unfold Sole; rw [e, e2]; exact ⟨this, fun t y u l => (mem_append.1 u).elim (un.1 t y · l) fun u => by cases mem_singleton.1 u; simp at l; omega, fun _ p o => ⟨p.num, o⟩⟩
  split
  · have : h.quit.fair < need P w.best.length ∧ h.quit.fair ≤ h.fair := by simp only [Host.quit]; generalize N.fin / _ = y; omega
    exact ⟨⟨by omega, bs.num.2⟩, by omega, fun _ p o => ⟨p.num.le (Nat.le_refl _) this.2 id, nofun, fun e => (o.cu e).imp_right (.imp_right (by omega)), nofun⟩⟩
  rename_i t; cases cx.uq _ _ (cx.ch c mc) ub (by simpa using t); have e : (mine E w w.best x).best = x :: w.best := by rw [e3, if_pos (by omega)]
  rw [e] at nm ⊢; refine ⟨⟨by dsimp only; split <;> omega, bs.num.2⟩, fun _ y u l => ?_, fun n p o => ?_⟩
  · rw [e2] at u; rw [e] at l ⊢; exact (mem_append.1 u).elim (fun u => by have := cx.long y u; simp at l; omega) mem_singleton.1
  split; exact ⟨p.num, nofun, o.cu, nofun⟩
  rename_i t; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true', Bool.not_eq_false, Nat.not_lt] at t; have k := ky h (mem_of_getElem? a) t.2 t.1
  refine ⟨⟨?_, fun e => by simp [show Y.key h.st = none from e] at k⟩, nofun, fun e => .inl ((o.cu e).resolve_right fun y => by simp [off_not f y.1] at t), nofun⟩
  show _ * min _ _ ≤ _; rcases o.far (by have := Y.par.2.2; omega) with rfl | y
  · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) ?_; have := Nat.mul_div_le (x :: w.best).length P.bound.2; unfold need; rw [Nat.mul_add]; simp only [length_cons] at this ⊢; omega
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left ..)) (Nat.le_succ_of_le y)
include kf
theorem Ih.booted {own grp born upto src adv ro on} (I : Ih E Y κ w) (m : Mid U E z w) (a : move E w (.boot i own grp born upto src adv ro on co) = some v) : Ih E Y κ v := by
  simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, grd, Bool.and_eq_true, decide_eq_true_eq] at a; obtain ⟨_, l, a⟩ := a
  generalize hs : src.getLeft?.bind _ = sn at a; generalize hf : Option.getD (Option.map (fun x : List P.File × P.Adv => x.1) _) _ = fs at a; generalize ha : Option.getD (adv.getD _) P.adv0 = ad at a
  generalize (HOrElse.hOrElse (_ : Option (N.Ro × Bool)) (_ : Unit → Option (N.Ro × Bool)) : Option (N.Ro × Bool)) = r at a; generalize hc : Cfg.mk _ _ _ _ = cf at a; generalize hh : Host.mk .. = h at a
  have ms : ∀ s ∈ sn, s ∈ w.snaps := fun s u => by rw [← hs] at u; obtain ⟨_, _, u⟩ := Option.bind_eq_some_iff.1 u; exact mem_of_getElem? u
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Y.boot cf fs ad r (m.cx f q Y.wt) fun x u => by
    rw [← hf] at u; cases sn; obtain ⟨_, _, u⟩ := mem_filterMap.1 u; exact I.files x (mem_of_getElem? u); exact Y.disk (I.snaps _ (ms _ rfl)).1.v x u
  have pa := (put_at (E := E) (h := h) l.1.1).1; have sm := (close_fm (E := E) (h := h) (co := co) (old := P.tip (P.boot cf fs ad r).1) (tok := some (.boot born upto adv.isSome)) (os := (P.boot cf fs ad r).2) pa rfl).same
  obtain ⟨g, d⟩ := close_cl (E := E) (co := co) (h := h) (old := P.tip (P.boot cf fs ad r).1) (tok := some (.boot born upto adv.isSome)) (os := (P.boot cf fs ad r).2) (List.getElem?_eq_some_iff.1 pa).1
  rw [a] at sm d; have lv := d.lv; have sh := (d.shown.resolve_right fun ⟨u, _, _, _, y⟩ => b4 u y).1; subst hh; simp only [Host.lv, Prod.mk.injEq] at lv sh
  obtain ⟨⟨v1, v2, v3, v4⟩, v5, ⟨v6, v7⟩, ⟨v8, -⟩, ⟨v9, -⟩, -⟩ := lv; rw [← v5] at b1 b2 b3 b5 b6; have np := need_pos Y (l := w.best.length)
  have fz : g.fair = 0 ∨ ∃ s, sn = some s ∧ s.tri = g.tri ∧ adv = none ∧ g.fair + P.bound.1 + 1 ≤ s.fair := by
    cases sn; exact .inl v6; rename_i s; simp only [Option.filter_some] at v6; split at v6; rotate_left; exact .inl v6
    cases adv; rotate_left; exact .inl v6; by_cases e : g.fair = 0; exact .inl e
    refine .inr ⟨s, rfl, by simp_all [Host.tri], rfl, ?_⟩; have : g.fair = s.fair - (1 + N.fin / P.bound.2) - P.bound.1 := v6; generalize N.fin / _ = y at this; omega
  have fl : g.fair < need P w.best.length := by rcases fz with e | ⟨s, e, -, -, y⟩; omega; have := (I.snaps s (ms s e)).1.num; omega
  refine I.new ⟨sm.1, sm.2.1, sm.2.2.1⟩ (fun x u => by simpa [d.snaps, put] using u) (d.snaps ▸ subset_append_left ..) (fun x u => mem_append.1 (d.files ▸ u)) (fun j e => (d.oth j e).trans (put_inv l.1.1 e)) d.new
    ⟨(Y.mono (fun _ => id) (Nat.zero_le _)).1 _ b1, by rw [b3, ← hc]; simp only [Host.g, v2, v3, v4, and_self], by omega⟩ ⟨fl, v7, fun e => by simp [b2] at e, g, by simp [d.snaps], rfl⟩ fun e => ?_
  suffices ∃ n, Y.G w.chains (κ g.tri) g.st n ∧ Far g n from this.imp fun n y => ⟨y.1, ⟨by have := y.2; unfold Far at this; rw [Nat.mul_add] at this; omega, fun _ => y.2⟩, by simp [sh]⟩
  rw [v9] at e; simp only [Bool.or_eq_false_iff] at e; rcases adv with _ | _ | _; rotate_left; exact ⟨0, b5 ha.symm _, far0 Y (fz.resolve_right fun ⟨_, _, _, y, _⟩ => nomatch y)⟩; cases e.2
  cases sn; exact ⟨0, b5 ha.symm _, far0 Y (fz.resolve_right fun ⟨_, y, _⟩ => nomatch y)⟩
  rename_i s; have e := e.1; simp only [Option.filter_some] at e; split at e; rotate_left; cases e
  have tr : s.tri = g.tri := by simp_all [Host.tri]
  obtain ⟨bs, p⟩ := I.snaps s (ms s rfl); obtain ⟨n, p⟩ := p e; simp only [Host.tri, Prod.mk.injEq] at tr
  obtain ⟨k, k1, k2⟩ := b6 _ _ n _ bs.v p.g (kf.1 s (m.le.snaps (ms s rfl))) (by rw [bs.cf.1, ← hc, Host.g, tr.2.1, v2]) (by rw [bs.cf.2.1, ← hc, tr.2.2, v3]) (by rw [← hf, ← ha]; rfl)
  refine ⟨k, by simpa only [Host.tri, tr] using k2, fz.elim (far0 Y) fun ⟨_, e', _, _, y⟩ => ?_⟩
  cases e'; have := Nat.mul_le_mul_left P.bound.2 (show g.fair + 1 + 2 ≤ s.fair by have := Y.par.1; omega); have := p.num.1; have := Y.par.2.1; unfold Far; rw [Nat.mul_add _ _ 2] at *; omega
theorem Ih.moved {x} (I : Ih E Y κ w) (c : U.word x.co) (a : move E w x = some v) (m : Mid U E z w) (m' : Mid U E z v) (ky : ∀ h ∈ w.hosts, h.able E w = true → N.pace ≤ h.passes → (Y.key h.st).isSome) : Ih E Y κ v := by
  have a0 := a; have l := m'.le; cases x
  case boot => exact I.booted f q kf m a
  case act => obtain ⟨_, _, _, _, u, -, g, -, e, rfl⟩ := act_inv (U := U) a; exact Ih.feed f q kf (by rcases e with rfl | rfl; exact I; exact I.same _) (m.go g ((feed_fm ..).le.trans l)) l
  all_goals simp only [LedgerRules.HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at a
  case image =>
    obtain ⟨s, x, rfl⟩ := a; obtain ⟨x, l⟩ := Option.filter_eq_some_iff.1 x; have l := of_decide_eq_true l; have ms := mem_of_getElem? x; obtain ⟨bs, p⟩ := I.snaps s ms; have := need_pos Y (l := w.best.length)
    exact I.new ⟨rfl, rfl, rfl⟩ (fun _ => .inl) (fun _ => id) (fun _ => .inl) (fun _ => put_inv l) (put_at (E := E) l).1 (bs.to (fun _ => id) (Nat.le_refl _) rfl ⟨Nat.zero_le _, bs.num.2⟩)
      ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) this, rfl, fun _ => .inr ⟨rfl, rfl⟩, s, ms, rfl⟩ fun e => (p e).imp fun _ y => y.to (fun _ => id) (Nat.le_refl _) rfl (y.num.le (Nat.le_refl _) (Nat.zero_le _) id)
  case mine => obtain ⟨_, x, _, _, _, _, rfl⟩ := a; exact I.mined f q m m' (mem_of_find?_eq_some x) ky
  case pass => obtain ⟨_, x, rfl⟩ := a; exact Iw.pass f q kf c I m l x
  case press => subst a; unfold Ih; rw [answer_eq.1.2.2.1]; exact I.answer fun _ _ _ _ => Ho.wk
  case lose => obtain ⟨_, rfl⟩ := a; exact I.same _ (a := fun _ _ a => let ⟨h, x, e⟩ := map_inv a; ⟨h, x, by rw [e]; split; exact ⟨rfl, ⟨rfl, rfl⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => rfl⟩; exact .refl⟩)
  case wait => subst a; exact I.same _ ⟨Nat.le_add_right .., rfl, rfl, rfl, rfl⟩
  case new => obtain ⟨_, rfl⟩ := a; exact I.same _
  case mean => obtain ⟨_, _, rfl⟩ := a; exact I.same _
  case lie => subst a; exact I.same _
  case drop =>
    obtain ⟨_, _, rfl⟩ := a; exact Ih.feed f q kf (I.same _ (a := fun _ _ a => let ⟨h, x, e⟩ := map_inv a; ⟨h, x, e ▸ ⟨rfl, ⟨rfl, rfl⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, id⟩⟩))
      (m.go (Go.refl.soft _ (o := by rw [map_map]; exact map_congr_left fun _ _ => arms_e fun _ => by split <;> rfl)) ((feed_fm ..).le.trans l)) l
  case reply => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := a; exact I.feed f q kf m l
  case forge => obtain ⟨_, _, _, _, rfl⟩ := a; exact I.feed f q kf m l
  case net => obtain ⟨y, rfl⟩ := a; exact I.feed f q kf m l fun _ _ _ _ e => by cases e; exact y
  all_goals subst a; exact I.feed f q kf m l
omit kf
theorem Play.ih (ky : ∀ w, Play U E w → ∀ h ∈ w.hosts, h.able E w = true → N.pace ≤ h.passes → (Y.key h.st).isSome) (p : Play U E w) : Kf Y κ w → Ih E Y κ w :=
  p.mv (I := fun w => Kf Y κ w → Ih E Y κ w) (fun _ => ⟨nofun, nofun, nofun⟩) (fun _ _ i k => (i k).same _) fun w _ v _ p i c a m m' ⟨_, e⟩ k => by
    subst e; exact (i (Kf.le (by exact k) m.le)).moved f q (by exact k) c a m m' (ky w p)
omit f q in
theorem KeyedL.fn [Nonempty Y.K] (a : KeyedL E w Y.key) (l : Leads w Y.Fine) : ∃ κ, Kf Y κ w := by
  have : ∀ t, ∃ k, ∀ s ∈ w.snaps, s.tri = t → ∀ j ∈ Y.key s.st, j = k := fun t => by
    by_cases e : ∃ s ∈ w.snaps, s.tri = t ∧ ∃ j, j ∈ Y.key s.st; obtain ⟨s, m, rfl, j, e⟩ := e; exact ⟨j, fun g u t k x => a.2 g u s m t k x j e⟩
    exact ⟨Classical.ofNonempty, fun s m x j y => absurd ⟨s, m, x, j, y⟩ e⟩
  exact ⟨fun t => (this t).choose, fun s m => (this _).choose_spec s m rfl, l⟩
theorem Play.cx (Y : Sync U) (p : Play U E w) : Cx U w.chains w.best := p.mv (I := fun w => Cx U w.chains w.best) ⟨by simp [Univ.ch], q, by simp, by simp, by simp, by simp⟩ (fun _ _ => id) fun _ _ _ _ _ _ _ _ _ m _ => m.cx f q Y.wt
/-- liveness of the screen: advice kept or lost, not edited -/
theorem live_screen [Nonempty Y.K] (ky : ∀ w, Play U E w → KeyedL E w Y.key) (p : Play U E w) (ld : Leads w Y.Fine) (m : h ∈ w.hosts) (e : h.ln.edit = false) : liveS E w h := fun ⟨a, b, c, d⟩ => by
  obtain ⟨κ, k⟩ := (ky w p).fn ld; obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; obtain ⟨n, -, o⟩ := ((p.ih f q (fun w p => (ky w p).1) k).hosts j h m).2.2 e; have cx := p.cx f q Y
  obtain ⟨l, s, s1, s2, s3⟩ := o.see (by have := Y.par.2.2; omega) b (by simpa [Host.kn] using (Bool.and_eq_true_iff.1 a).1) (by rintro e; simp [e] at d)
  rw [(Y.lit l).1, chain_eq q cx.ch cx.best, s1]; simp [s2, s3]
omit f q in
/-- when the game opens a debt the program is on, at the best tip -/
theorem Pot.ready (p : Pot Y κ w h n) (cx : Cx U w.chains w.best) (r : h.ready E w = true) : Y.Lit h.st w.best ∧ Y.On h.st w.now := by
  simp only [Host.ready, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at r; obtain ⟨⟨⟨-, s, s1, s2⟩, _, s3, s4⟩, -⟩ := r; cases s1.symm.trans s3
  obtain ⟨-, -, c, c1, c2, d, d1, d2, d3⟩ := p.sh s s1; cases cx.uq _ _ (cx.ch c c1) (cx.ch _ cx.best) (c2.trans s4)
  obtain ⟨rfl, y⟩ := d3.resolve_left (Nat.not_lt.2 (cx.long d d1)); exact ⟨d2, y s2⟩
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.live_screen
