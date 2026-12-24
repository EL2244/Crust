import WalletProgram.KeyPhaseEnds
/-! Liveness for addresses: the request goes out with the act; the next pass answers it. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step Kf
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {U : Univ L.prog} (G : HushGames.Env N) (w : World L.prog)
def OnS (s : L.prog.St) (t : Nat) : Prop := s.2.s.seen = 1000 * t ∧ ∀ co a, (s.2.s.on ⟨1000 * t, 1000 * t, co, a⟩).isSome
def WA (p : Nat) (q : Gp N × Req E) (s : N.I) : Prop := ∃ a f t lab y d, Ans L G p q (.addr a f t lab) y ∧ named G w p s lab = true ∧ ApC w p d ∧ ∀ t ∈ L.tags q, t.2 ∈ L.gave (.card d)
def Tm (h : WH L) (a : Arm N) : Prop := w.best.length ≤ a.t0 ∨ w.best.length ≤ a.t0 + 1 ∧ h.passes = 0
def Opn (j : Nat) (h : WH L) (id : Nat) (r : Rec L.prog) : Prop := r.h = j ∧ r.lie = false ∧ r.back = false ∧ r.ans = none ∧ r.id = id ∧ r.who = some h.own
def Db (j : Nat) (h : WH L) (a : Arm N) (B : Nat → Prop) : Prop := Tm w h a ∧ ∃ s n k r, w.acts[a.id]? = some (.addr s n) ∧ Opn j h a.id r ∧ WA G w h.own r.q s ∧ (h.own, a.id) ∈ w.means ∧ w.recs[k]? = some r ∧ r.m ∈ h.on ∧ B k
abbrev Xa := Option (Nat × (Nat → Prop) × List Nat)
def Ad (X : Xa) : Prop := ∀ j h, w.hosts[j]? = some h → (∀ A o, X = some (j, A, o) → h.on ⊆ o) ∧ (h.ln.edit = false → ∀ a ∈ h.armed, a.owe ≠ none → w.pay a.id = none → Db G w j h a fun k => ∀ A o, X = some (j, A, o) → A k)
variable {G w} {v z : World L.prog} {h g : WH L} {X : Xa} {i : Nat} {co : N.I} (Λ : LawsQ L U G)
attribute [local irreducible] close feed emit answer pass
theorem le_act (x : Le w v) {i : Nat} {a} (h : w.acts[i]? = some a) : v.acts[i]? = some a := by obtain ⟨l, e⟩ := x.acts; rw [← e, getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem le_pay (x : Le w v) {i} (h : v.pay i = none) : w.pay i = none := by unfold World.pay; split; (rename_i e; simp [World.pay, le_act x e] at h); rfl
theorem act_inv' {a sure} (m : move G w (.act i a sure co) = some v) : ∃ h id x l u, w.hosts[i]? = some h ∧ Go U G w u ∧ u.acts[id]? = some x ∧ (u = w ∨ u = tell G { w with acts := w.acts ++ l } id x) ∧ (x.src.all fun s => (h.accs G w).any (N.avk ·.1 == s)) = true ∧
    v = feed G i co u (.act id x (a.isRight || !sure) (if N.fixed then h.on.filter (h.who G · |>.isSome) else [])) := by
  simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, grd, Bool.and_eq_true] at m; obtain ⟨g, u, x, e, _, y, _, -, rfl⟩ := m
  refine ⟨g, _, x, a.getLeft?.toList, _, u, ?_, ?_, ?_, y.2, rfl⟩ <;> split
  exact .refl; exact ((Go.refl (U := U) (E := G)).soft { w with acts := w.acts ++ a.getLeft?.toList } (st_new fun t m => by cases a <;> simp at m; cases e; exact m ▸ y.1.2) (c := prefix_append ..)).soft _
  · cases a <;> simp_all
  · cases a <;> simp_all [tell]
  exact .inl rfl; exact .inr rfl
theorem idx_hon {p : Nat} : ∀ {l : List (Option Nat)} {m : Nat}, (l.filterMap id).Nodup → l[m]? = some (some p) → m = l.idxOf (some p)
  | y :: l, 0, _, h => by cases h; simp
  | y :: l, m + 1, nd, h => by
    rw [getElem?_cons_succ] at h; have : y ≠ some p := by rintro rfl; exact (nodup_cons.1 nd).1 (mem_filterMap.2 ⟨_, mem_of_getElem? h, rfl⟩)
    rw [idxOf_cons, beq_false_of_ne this, if_neg nofun, ← idx_hon (by cases y; exact nd; exact (nodup_cons.1 nd).2) h]
theorem emits_shw {c now co a m d x} : ∀ (os : List _) (b : Host L c), .shw m d x ∈ os → .ask m b.id (c.grp, .shw d x) ∈ (os.foldl (Host.emit · now co a) b).out
  | o :: os, b, u => by
    rcases mem_cons.1 u with rfl | u; exact (emits_hk os _).sub (mem_append_right _ mem_cons_self)
    have : (b.emit now co a o).id = b.id := by unfold Host.emit; (repeat' split) <;> rfl
    exact this ▸ emits_shw os _ u
theorem issue_asks {s : L.prog.St} {t id a j ag hd k lab p d} (o : OnS s t) (e : key s = some k) (x : ShwAt L U G j s.1.grp k a lab ((L.fn s.1).cdAcct d) p d) (m : (s.1.me, d) ∈ s.2.s.cards) :
    ∃ q, .ask s.1.me id q ∈ (L.prog.step s t co (.act id (.addr a j) ag hd)).2 ∧ (U.rq p q → ∃ f s y, Ans L G p q (.addr a f s lab) y) ∧ ∀ t ∈ L.tags q, t.2 ∈ L.gave (.card d) := by
  obtain ⟨c, b⟩ := s; obtain ⟨x, x1, x2⟩ := x; obtain ⟨k0, u⟩ := Option.isSome_iff_exists.1 (o.2 (L.dn co) (L.ora b.e [] [] [])); have c0 := on_cor u; dsimp only at c0
  obtain rfl : k0.k = k := by simpa [key, c0] using e
  obtain ⟨y, y1, y2⟩ := x2 k0.v.chain.length k0.v.tip (L.dn co); refine ⟨_, ?_, y2⟩
  simp only [Link.prog, Host.step, c0, Option.bind_some, x1, Option.map_some, Option.getD_some]; refine emits_shw _ _ (mem_append_left _ ?_)
  have s := o.1; dsimp only at s ⊢; rw [if_neg (by omega)]; simp only [act, user]; erw [u]; exact mem_flatMap.2 ⟨_, Option.mem_toList.2 y1, mem_map.2 ⟨_, mem_filter.2 ⟨m, by simp⟩, rfl⟩⟩
include Λ
theorem WA.le (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) {p q s} (d3 : WA G w p q s) : WA G v p q s := by
  obtain ⟨a, f, t, lab, y, d, w1, w2, w3, w4⟩ := d3; refine ⟨a, f, t, lab, y, d, w1, ?_, w3.le l, w4⟩; unfold named at w2 ⊢; split; rwa [if_pos ‹_›] at w2
  rw [if_neg ‹_›] at w2; simp only [Bool.and_eq_true, any_eq_true, Option.any_eq_true] at w2 ⊢; exact w2.imp_right fun ⟨γ, a, k, b, c⟩ => ⟨γ, a, k, key_mono Λ.A (mid_kw Λ m).2 (mid_kw Λ n).2 (le_ap l) a b, c⟩
theorem Db.to {j x y B B'} (d : Db G w j h x B) (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) (o : g.own = h.own) (e : y.id = x.id) (t : Tm w h x → Tm v g y)
    (c : ∀ s n k r, w.acts[x.id]? = some (.addr s n) → Opn j h x.id r → WA G w h.own r.q s → (h.own, x.id) ∈ w.means → w.recs[k]? = some r → r.m ∈ h.on → B k → (h.own, x.id) ∈ v.means ∧ v.recs[k]? = some r ∧ r.m ∈ g.on ∧ B' k) : Db G v j g y B' := by
  obtain ⟨d0, s, n', k, r, d1, d2, d3, d4, d5, d6, d7⟩ := d; unfold Db Opn; rw [o, e]; exact ⟨t d0, s, n', k, r, le_act l d1, d2, d3.le Λ m n l, c _ _ _ _ d1 d2 d3 d4 d5 d6 d7⟩
theorem Ad.wk (I : Ad G w X) (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) (f : ∀ (j : Nat) g, v.hosts[j]? = some g → X = none ∧ (∀ y ∈ g.armed, y.owe = none) ∨ ∃ h, w.hosts[j]? = some h ∧ ((g.own, g.ln.edit, g.on) = (h.own, h.ln.edit, h.on) ∧ g.passes ≤ h.passes ∧ ArmR w h.armed g.armed) ∧
    (∀ y ∈ g.armed, y.owe ≠ none → (h.own, y.id) ∈ w.means → (h.own, y.id) ∈ v.means) ∧ ∀ (k : Nat) r, w.recs[k]? = some r → r.h = j → r.ans = none → v.recs[k]? = some r) (b : v.best = w.best := by rfl) : Ad G v X := fun j g a => by
  rcases f j g a with ⟨rfl, f1⟩ | ⟨h, p, ⟨q, q1, q2⟩, r, s⟩; exact ⟨nofun, fun _ y u o => absurd (f1 y u) o⟩
  simp only [Prod.mk.injEq] at q; refine ⟨q.2.2 ▸ (I j h p).1, fun e y u o t => ?_⟩; have t := le_pay l t; obtain ⟨x, x1, x2, x3, x4⟩ := q2 y u o t
  exact ((I j h p).2 (q.2.1 ▸ e) x x1 x3 (x2 ▸ t)).to Λ m n l q.1 x2.symm (by unfold Tm; rw [b]; omega) fun _ _ k _ _ c _ d e f y' => ⟨x2 ▸ r y u o (x2 ▸ d), s k _ e c.1 c.2.2.2.1, q.2.2 ▸ f, y'⟩
theorem Ad.same (I : Ad G w X) (m : Mid U G z w) (n : Mid U G z v) (l : Le w v) (f : ∀ (j : Nat) g, v.hosts[j]? = some g → ∃ h, w.hosts[j]? = some h ∧ (g.own, g.ln.edit, g.on) = (h.own, h.ln.edit, h.on) ∧ g.passes ≤ h.passes ∧ ArmR w h.armed g.armed := by exact fun _ g a => ⟨g, a, rfl, Nat.le_refl _, .refl⟩)
    (r : ∀ (k : Nat) r, w.recs[k]? = some r → r.ans = none → v.recs[k]? = some r := by exact fun _ _ a _ => a) (t : w.means ⊆ v.means := by exact fun _ => id) (b : v.best = w.best := by rfl) : Ad G v X :=
  I.wk Λ m n l (fun j g a => let ⟨h, p, q⟩ := f j g a; .inr ⟨h, p, q, fun _ _ _ u => t u, fun k x y _ => r k x y⟩) b
theorem wa_dev (m : Mid U G z w) {p q s id n} (l : p < G.seeds.length) (a : WA G w p q s) (b : w.acts[id]? = some (.addr s n)) (c : (p, id) ∈ w.means) : ∃ a f t lab y, Ans L G p q (.addr a f t lab) y ∧ devB G w p q co = some (.addr a f t lab, y) ∧ approves G w p id (.addr a f t lab) = true := by
  obtain ⟨a, f, t, lab, y, d, w1, w2, ⟨q0, s0, y0, w3⟩, w4⟩ := a; refine ⟨a, f, t, lab, y, w1, ?_, by simp [approves, b, c, w2]⟩
  have e := getElem?_eq_getElem l; obtain ⟨pg, u, u'⟩ := w1 _ e co; obtain ⟨-, _, -, _, _, -, t0, -⟩ := ((mid_kw Λ m).2.ap w3).1.1; have t0 : L.prog.tags q0 = [] := Λ.Q.tag t0 (.inl ⟨_, rfl⟩)
  obtain ⟨_, w3⟩ := w3; obtain ⟨r, r1, r2⟩ := mem_map.1 w3; simp only [Rec.ess, Prod.mk.injEq] at r2
  simp only [devB, e, Option.bind_some]; rw [if_pos, show L.prog.dev _ q co = _ from u]; exact congrArg (Option.map (·, y)) u'
  exact all_eq_true.2 fun x u => Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨r, r1, by simp [r2, t0]; exact w4 x u⟩))
theorem Ad.ans {k no} (I : Ad G w X) (m : Mid U G z w) (n : Mid U G z (answer G w k co no)) (c : U.word co) : Ad G (answer G w k co no) X := by
  rcases answer_do (E := G) (w := w) (k := k) (co := co) (no := no) with ⟨e, -⟩ | ⟨r, p, r1, r2, r3, ⟨_, _, e1⟩, e3, e2⟩; (rw [e]; exact I)
  intro j g a; obtain ⟨h, b, e⟩ := Option.map_eq_some_iff.1 (e2 j ▸ a); subst e; obtain ⟨kw, wi⟩ := mid_kw Λ m; have s0 := kw.recs r (mem_of_getElem? r1); split
  · exact ⟨fun A o u => filter_sublist.subset.trans ((I j h b).1 A o u), fun _ y u o => by obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact absurd rfl o⟩
  rename_i nn; refine ⟨(I j h b).1, fun ed y u o t => ?_⟩; obtain ⟨x, u1, rfl⟩ := mem_map.1 u; split at o; exact absurd rfl o
  rename_i cd; rw [if_neg cd] at t ⊢; have t := le_pay answer_le t
  refine ((I j h b).2 ed x u1 o t).to Λ m n answer_le rfl rfl (by unfold Tm; rw [answer_eq.1.2.2.1]; exact id) fun s _ k' r' d1 d2 d3 d4 d5 d6 d7 => ⟨?_, ?_, d6, d7⟩
  · rw [e3]; split; rotate_left; exact d4
    rename_i us; refine mem_filter.2 ⟨d4, bne_iff_ne.2 fun e => cd ?_⟩; simp only [Prod.mk.injEq] at e; suffices r.pay = none by simp [us, e, this]
    obtain ⟨⟨sc, y⟩, y1, y2⟩ := (Option.any_eq_true ..).1 us; obtain ⟨y1, y3⟩ := Option.filter_eq_some_iff.1 y1; have D := (wi.drew ((m.fin.ins.le m.le).rq r (mem_of_getElem? r1) p r2) c y1).1.1
    unfold Rec.pay; split; rotate_left; rfl
    obtain ⟨_, x1, sd, x2, co', _, _, x3, x4⟩ := s0 _ ‹_›; cases r2.symm.trans x1; have := Λ.B.free (co := co') D x2; rw [show L.dev sd r.q co' = _ from x3] at this; cases x4.symm.trans this
    simp [approves, ← e.2, t] at y3
  · rw [e1, getElem?_set_ne, d5]; rintro rfl; cases r1.symm.trans d5; cases r2.symm.trans d2.2.2.2.2.2; obtain ⟨_, _, _, _, _, w1, w2, w3⟩ := wa_dev (co := co) Λ m (kw.at b).own d3 d1 d4
    have np := ans_pay s0 r2 w1 nofun; cases no; rotate_left; simp [d2.1, d2.2.2.1] at nn; simp [w2, d2.2.2.2.2.1, w3, np, Option.filter] at cd; cases cd
theorem Ad.feed {x} (I : Ad G w X) (m : Mid U G z w) (n : Mid U G z (feed G i co w x))
    (ac : ∀ h ∈ w.hosts[i]?, ∀ id t ag hd, x = .act id t ag hd → X = none ∧ w.acts[id]? = some t ∧ ∀ s j, t = .addr s j → h.ln.edit = false → (slp w h).ready G w = true → ∀ m ∈ h.on, h.who G m = some h.own →
      ∃ q, .ask m id q ∈ (L.prog.step h.st w.now co x).2 ∧ (U.rq h.own q → WA G w h.own q s) := by exact fun _ _ => nofun) : Ad G (feed G i co w x) X := by
  cases a : w.hosts[i]? with
  | none => rw [show LedgerRules.HushGames.feed G i co w x = w by unfold LedgerRules.HushGames.feed; rw [a]]; exact I
  | some h =>
    obtain ⟨g, f⟩ := feed_fed (E := G) (co := co) (x := x) a; obtain ⟨b, e, eb⟩ := feed_em (E := G) (co := co) (x := x) a; have fm := feed_fm (E := G) i co w x; have l := fm.le
    generalize LedgerRules.HushGames.feed G i co w x = v at *; obtain ⟨ls, er, e2, e3⟩ := e.recs; have rc (k : Nat) (r) (u : w.recs[k]? = some r) : v.recs[k]? = some r := by rw [er, getElem?_append_left (List.getElem?_eq_some_iff.1 u).1, u]
    have ps : g.passes ≤ h.passes := by have := f.fair; split at this <;> simp at this <;> omega
    intro j t u; by_cases c : j = i; rotate_left
    · rw [f.oth j c] at u; exact (I j t u).imp_right fun I ed y p o q => (I ed y p o (le_pay l q)).to Λ m n l rfl rfl (by unfold Tm; rw [fm.same.2.2.1]; exact id) fun _ _ k r _ _ _ d e s y => ⟨f.rest.1 ▸ d, rc k r e, s, y⟩
    subst c; cases f.new.symm.trans u; refine ⟨f.fix.2.1 ▸ (I j h a).1, fun ed y p o q => ?_⟩; have q := le_pay l q; rw [f.ln.1] at ed; obtain ⟨y0, y1, y2, y3, y4⟩ := e.arms g u y p o q
    have old {c} (r : ArmR w h.armed c) (y1 : y0 ∈ c) : Db G v j g y fun k => ∀ A o, X = some (j, A, o) → A k := by
      obtain ⟨x, x1, x2, x3, x4⟩ := r y0 y1 y3 (y2 ▸ q)
      exact ((I j h a).2 ed x x1 x3 (x2 ▸ y2 ▸ q)).to Λ m n l f.cfg.1 (x2.trans y2).symm (by unfold Tm; rw [fm.same.2.2.1]; omega) fun _ _ k r _ _ _ d e s y => ⟨f.rest.1 ▸ d, rc k r e, f.fix.2.1 ▸ s, y⟩
    rcases eb with r | ⟨id, t, ag, hd, c, ex, r, rfl⟩; exact old r y1; rcases mem_cons.1 y1 with rfl | y1; rotate_left; exact old r y1
    obtain ⟨rfl, a1, a2⟩ := ac h a _ _ _ _ ex; dsimp only at y2 y3 y4; subst y2; unfold debt at y3; dsimp only at y3; split at y3; rotate_left; exact absurd rfl y3
    rename_i rd; cases t; (simp [World.pay, a1] at q); rotate_left; exact absurd rfl y3
    have sl : (slp w h).own = h.own ∧ (slp w h).on = h.on ∧ (slp w h).who G = h.who G := by unfold slp; split <;> exact ⟨rfl, rfl, rfl⟩
    simp only [sl, ne_eq, ite_eq_right_iff, Classical.not_imp, Bool.and_eq_true, any_eq_true, beq_iff_eq, contains_iff_mem] at y3; obtain ⟨⟨mn, t, t1, t2⟩, -⟩ := y3
    obtain ⟨_, q1, q2⟩ := a2 _ _ rfl ed rd t t1 t2; obtain ⟨r, r1, rfl, r2, rfl⟩ := e3 _ _ _ q1; have r3 := (e2 r r1).1; have rm : r ∈ v.recs := er ▸ mem_append_right _ r1; obtain ⟨k, r4⟩ := mem_iff_getElem?.1 rm
    have wh : r.who = some h.own := r3.2.2.2.2.trans t2; obtain ⟨a, f', t, lab, y', d, w1, w2, w3, w4⟩ := q2 ((n.fin.ins.le n.le).rq r rm _ wh)
    refine ⟨.inl (by rw [fm.same.2.2.1]; omega), _, _, k, r, le_act l a1, ⟨r3.1, r3.2.1, r3.2.2.1, r3.2.2.2.1, r2, f.cfg.1 ▸ wh⟩, ?_, f.cfg.1 ▸ f.rest.1 ▸ mn, r4, f.fix.2.1 ▸ t1, nofun⟩
    rw [f.cfg.1]; exact WA.le Λ m n l ⟨a, f', t, lab, y', d, w1, w2, w3, w4⟩
theorem Ad.re {A B o} (I : Ad G w (some (i, A, o))) (f : ∀ k r p s y, w.recs[k]? = some r → (r.h = i ∧ r.lie = false ∧ r.back = false) → r.m ∈ o → r.who = some p → Ans L G p r.q s y → (∀ z n, s ≠ .pay z n) → A k → B k) : Ad G w (some (i, B, o)) := fun j h a =>
  ⟨fun _ _ e => by cases e; exact (I _ h a).1 _ _ rfl, fun e y u p q => let ⟨d0, s, n, k, r, d1, d2, d3, d4, d5, d6, d7⟩ := (I j h a).2 e y u p q; ⟨d0, s, n, k, r, d1, d2, d3, d4, d5, d6, fun _ _ e => by
    cases e; obtain ⟨_, _, _, _, _, _, w1, -⟩ := d3; exact f k r _ _ _ d5 ⟨d2.1, d2.2.1, d2.2.2.1⟩ ((I _ h a).1 _ _ rfl d6) d2.2.2.2.2.2 w1 nofun (d7 _ _ rfl)⟩⟩
theorem Ad.rep {slow u x l} (c : U.word co) (I : Ad G v (some (i, Lf u (x :: l), h.on))) (m : Mid U G z v) (n : Mid U G z (pRep G i h slow co v x)) (le : Le u v) (a : u.recs[x.2]? = some x.1) (s0 : x.1.seen0 G) :
    Ad G (pRep G i h slow co v x) (some (i, Lf u l, h.on)) := by
  obtain ⟨r, k⟩ := x; dsimp only at a s0
  have tl {v t k'} (le : Le u v) (t1 : v.recs[k']? = some t) (y : Lf u ((r, k) :: l) k') (f : k' = k → r.back = false → (t.h, t.m, t.q, t.who, t.lie) = (r.h, r.m, r.q, r.who, r.lie) → False) : Lf u l k' :=
    ⟨(mem_cons.1 y.1).resolve_left fun e => by cases e; obtain ⟨_, p, q⟩ := le.recs _ _ a; cases t1.symm.trans p; exact f rfl (y.2 r a) (congrArg (fun t => (t.h, t.m, t.q, t.who, t.lie)) q.1 :), y.2⟩
  have lz := n.le; unfold pRep at n lz ⊢; dsimp only at n lz ⊢; split
  · exact I.re Λ fun _ t _ _ _ t1 t2 t5 t6 _ _ y => tl le t1 y fun _ b e => by simp_all
  rw [if_neg ‹_›] at n lz; split
  · rw [if_pos ‹_›] at n; refine Ad.same Λ (I.re Λ fun _ t _ _ _ t1 t2 t5 t6 w1 w4 y => tl le t1 y fun _ b e => ?_) m n ((Fm.refl (E := G) (i := i) v).at).le fun _ _ u => ?_
    · simp only [Prod.mk.injEq] at e; have := ans_pay s0 (e.2.2.2.1 ▸ t6) (e.2.2.1 ▸ w1) w4; simp_all
    · obtain ⟨t, p, rfl⟩ := at_inv u; refine ⟨t, p, ?_⟩; split; exact ⟨rfl, Nat.le_refl _, .map fun _ => by split <;> exact ⟨rfl, fun o _ => ⟨o, by simp⟩⟩⟩; exact ⟨rfl, Nat.le_refl _, .refl⟩
  rw [if_neg ‹_›] at n lz; rename_i y _; simp only [Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, Bool.not_eq_true] at y
  have l2 := (feed_fm ..).le.trans lz; have m2 := m.go (go_back (k := k) c .refl) l2; have l1 : Le (answer G v k co false) (pBack G co v k) := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, recs_e (map_modify' (by exact fun _ => rfl) ..)⟩
  have m1 := m.go (Go.refl.answer (k := k) (no := false) c) (l1.trans l2); obtain ⟨s, s1, s2⟩ := (le.trans (answer_le (E := G) (k := k) (co := co) (no := false))).recs k r a
  have sa : s.ans ≠ none := by
    rcases (answer_eq (E := G) (w := v) (k := k) (co := co) (no := false)).2.2.2 with ⟨b, d⟩ | ⟨_, _, _, _, _, y, _, b⟩ <;> rw [b] at s1; exact d s s1 (by rw [show s.who = r.who from congrArg (·.who) s2.1]; intro x; simp [x] at y)
    rw [getElem?_set_self (List.getElem?_eq_some_iff.1 y).1] at s1; cases s1; nofun
  refine Ad.feed Λ (((I.ans Λ m m1 c).same Λ m1 m2 l1 (r := fun k' t t1 t2 => ?_)).re Λ fun k' t _ _ _ t1 t2 _ _ _ _ y => tl (le.trans (answer_le.trans l1)) t1 y fun f _ _ => ?_) m2 n
  · have : k ≠ k' := by rintro rfl; cases s1.symm.trans t1; exact sa t2
    simp [pBack, getElem?_modify, this, t1]
  · subst f; simp [pBack, s1] at t1; subst t1; cases t2.2.2
theorem Ad.passed {slow} (c : U.word co) (I : Ad G w none) (m : Mid U G z w) (l : Le (pass G w i h slow co) z) (a : w.hosts[i]? = some h) : Ad G (pass G w i h slow co) none := by
  let Q (v : World L.prog) := ∃ u : World L.prog, Ad G v (some (i, Lf u [], h.on))
  have J : Ad G w (some (i, fun _ => True, h.on)) := fun j g b => ⟨fun _ _ e => by cases e; cases a.symm.trans b; exact fun _ => id, fun e y u p q => ((I j g b).2 e y u p q).to Λ m m (.refl _) rfl rfl id fun _ _ _ _ _ _ _ d e f _ => ⟨d, e, f, fun _ _ e => by cases e; trivial⟩⟩
  have nt {X v y} (m : Mid U G z v) (n : Mid U G z (pNet G i co v y)) (I : Ad G v X) : Ad G (pNet G i co v y) X := by unfold pNet at n ⊢; split; (rw [if_pos ‹_›] at n; exact I.feed Λ m n); exact I
  refine pass_rule (Q0 := fun v => Mid U G z v → Ad G v (some (i, fun _ => True, h.on))) (Q1 := fun _ v => Ad G v (some (i, fun _ => True, h.on)))
    (Q2 := fun l v => ∃ u, Le u v ∧ KWq U G u ∧ (∀ x ∈ l, u.recs[x.2]? = some x.1) ∧ Ad G v (some (i, Lf u l, h.on))) (Q3 := Q) (Q4 := Q) (Q5 := Q) (Q6 := Q) (Q7 := fun v => Ad G v none) c m l
    (fun n => ?_) (fun v m n q => nt m n (q m)) (fun v _ _ m n q => nt m n q) (fun v m q => ?_) (fun v r x m n ⟨u, a, k, d, I⟩ => ?_) (fun v m n ⟨u, _, _, _, I⟩ => ⟨u, I.feed Λ m n⟩)
    (fun v m n ⟨u, q⟩ => ⟨u, ?_⟩) (fun v m n ⟨u, I⟩ => ⟨u, I.feed Λ m n⟩) (fun v m n ⟨u, I⟩ => ⟨u, I.feed Λ m n⟩) fun v m ⟨_, I⟩ j g b => ⟨nofun, ?_⟩
  · refine J.same Λ m n ?_ ?_ ?_ ?_ ?_ <;> unfold pBeg <;> split
    all_goals first | rfl | exact fun _ => id | exact fun _ _ a _ => a | exact ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩ | (intro j g u0; obtain ⟨t, u, rfl⟩ := at_inv u0)
    · exact ⟨t, u, by split <;> exact ⟨rfl, Nat.le_refl _, .refl⟩⟩
    · obtain ⟨t, u1, rfl⟩ := at_inv u; exact ⟨t, u1, by split; exact ⟨rfl, Nat.zero_le _, .map fun _ => ⟨rfl, fun o _ => ⟨fun e => o (by simp [e]), .inr rfl⟩⟩⟩; exact ⟨rfl, Nat.le_refl _, .refl⟩⟩
  · exact ⟨v, .refl _, (mid_kw Λ m).1, fun x u => mem_zipIdx_iff_getElem?.1 u, q.re Λ fun k r _ _ _ p b _ _ _ _ _ => ⟨mem_map.2 ⟨(r, k), mem_zipIdx_iff_getElem?.2 p, rfl⟩, fun _ u => by cases p.symm.trans u; exact b.2.2⟩⟩
  · have e := d x mem_cons_self; exact ⟨u, a.trans (le_rep c).1, k, fun y t => d y (mem_cons_of_mem _ t), I.rep Λ c m n a e (k.recs _ (mem_of_getElem? e))⟩
  · unfold pOld at n ⊢; split; exact q; rw [if_neg ‹_›] at n; exact q.feed Λ m n
  · obtain ⟨t, b1, rfl⟩ := at_inv b; have K := (I j t b1).2; by_cases e : i = j
    · subst e; intro e y u p q; obtain ⟨-, _, _, _, _, _, _, _, _, _, _, d⟩ := K (by revert e; (repeat' split) <;> exact id) y (by revert u; (repeat' split) <;> exact id) p q; exact nomatch (d _ _ rfl).1
    · rw [if_neg e]; exact fun e y u p q => let ⟨d0, s, n, k, r, d1, d2, d3, d4, d5, d6, _⟩ := K e y u p q; ⟨d0, s, n, k, r, d1, d2, d3, d4, d5, d6, nofun⟩
theorem Ad.mined {c x} (I : Ad G w none) (m : Mid U G z w) (n : Mid U G z (mine G w c x)) (cx : Cx U w.chains w.best) (mc : c ∈ w.chains) (pc : 0 < N.pace) : Ad G (mine G w c x) none := fun j g a => by
  have e := (mine_e (E := G) (w := w) (c := c) (b := x)).1; have l : Le w (mine G w c x) := ⟨by simp [e], by simp [e], by simp [e], by simp [e], fun _ r h => ⟨r, by simp [e, h], .refl r⟩⟩
  rw [mine_hosts] at a; obtain ⟨h, b, rfl⟩ := map_inv a; refine ⟨nofun, ?_⟩; have mn : (mine G w c x).means = w.means := by simp only [mine, ring_def]
  have go {g : WH L} {y t} (o : g.own = h.own) (on : g.on = h.on) (id : y.id = t.id) (ed) (u : t ∈ h.armed) (p) (q : (mine G w c x).pay y.id = none) (tm : Tm w h t → Tm (mine G w c x) g y) : Db G (mine G w c x) j g y fun k => ∀ A o, (none : Xa) = some (j, A, o) → A k :=
    ((I j h b).2 ed t u p (id ▸ le_pay l q)).to Λ m n l o id tm fun _ _ _ _ _ _ _ d r f _ => ⟨mn ▸ d, e.2.2.2.2.2.2.2.2 ▸ r, on ▸ f, nofun⟩
  unfold mineH; dsimp only; split; exact fun ed y u p q => go rfl rfl rfl ed u p q (by unfold Tm; rw [e.2.2.1, if_neg (by omega)]; exact id)
  split <;> intro ed y u p q <;> obtain ⟨t, u1, rfl⟩ := mem_map.1 u; exact absurd rfl p
  split at p; exact absurd rfl p
  rename_i cd; rw [if_neg cd] at q; rw [if_neg cd]; refine go (t := t) rfl rfl rfl ed u1 p q ?_; have := cx.long c mc; unfold Tm; rw [e.2.2.1]; by_cases h.passes < N.pace <;> split <;> simp [*] <;> omega
/-- the act finds the card and asks -/
theorem act_asks {u : World L.prog} {id s j ag hd m} (p : Play U G w) (a : w.hosts[i]? = some h) (sr : ∃ k ∈ h.accs G w, N.avk k.1 = s) (jk : ∀ γ ∈ G.grps, ∀ r, s = N.avk (N.many (L.ro γ.gp r)) ∧ (∃ p d b, Gave L U G p d ∧ (L.fn0 γ.gp b).fit r d = true) → Λ.J γ j) (on : OnS h.st u.now) (b : 0 < h.beat) (o : m ∈ h.on) (x : h.who G m = some h.own) :
    ∃ q, .ask m id q ∈ (L.prog.step h.st u.now co (.act id (.addr s j) ag hd)).2 ∧ (U.rq h.own q → WA G w h.own q s) := by
  have kw := play_kw Λ p; have k := kw.at a; have wi := p.winv Λ.wf; have cd := (play_iq (Φ := .no) Λ p).card Λ kw a b o x; obtain ⟨ac, s1, rfl⟩ := sr
  obtain ⟨κ, ky⟩ : ∃ κ, h.ks.key = some κ := by obtain ⟨_, y⟩ := Option.isSome_iff_exists.1 (on.2 E.gen (L.ora h.st.2.e [] [] [])); exact ⟨_, by unfold HushGames.Host.ks State.ks; rw [on_cor y]; rfl⟩
  suffices ∃ d lab, m = h.st.1.me ∧ (m, d) ∈ h.ks.cards ∧ ApC w h.own d ∧ named G w h.own (N.avk ac.1) lab = true ∧ ShwAt L U G j h.st.1.grp κ (N.avk ac.1) lab ((L.fn h.st.1).cdAcct d) h.own d by
    obtain ⟨d, lab, rfl, a1, a2, a3, a4⟩ := this; obtain ⟨q, q1, q2, q3⟩ := issue_asks on ky a4 a1; exact ⟨q, q1, fun r => let ⟨f, t, y, z⟩ := q2 r; ⟨_, f, t, lab, y, d, z, a3, a2, q3⟩⟩
  unfold Host.accs at s1; rcases k.cases with e | ⟨γ, e⟩
  · have c := k.one e; have sd := getElem?_eq_getElem k.own; rw [(who_one e).1] at s1; simp only [Option.elim, ones, sd, Option.toList, flatMap_singleton] at s1; obtain ⟨n, n1, rfl⟩ := mem_map.1 s1; have n1 := mem_range.1 n1
    obtain ⟨d, d1, d2⟩ := cd.1 e n (Λ.Q.accts.2 ▸ n1); obtain ⟨l, l1, l2, l3⟩ := c.key κ ky; obtain ⟨_, r1, -, r2⟩ := Λ.Q.keys1 sd l1
    have r2 := r2 d (l3 (mem_map_of_mem d1)) j; unfold Link.fn at l2 d2 ⊢; rw [c.cfg.1] at l2 d2 ⊢; cases r1.symm.trans l2; rw [d2] at r2
    exact ⟨d, (true, N.nm n), (((who_one e).2 ..).1 x).1.trans c.cfg.2.symm, d1, (c.crd _ d1).2.1, any_eq_true.2 ⟨(_, n), mem_zipIdx_iff_getElem?.2 (by simp [ones, sd, n1]; rfl), by simp⟩, d2 ▸ r2⟩
  · obtain ⟨c, -, me, wh⟩ := k.gr e; obtain ⟨d, d1⟩ := cd.2 (fun y => nomatch e.symm.trans (who_one y).1) (.inr (by rw [ky]; rfl)); obtain ⟨r, r1, rfl, r2, -⟩ := c.key κ ky; obtain ⟨_, r3, r4, r5⟩ := c.crd _ d1; cases (c.ros r r1).symm.trans r3
    rw [e] at s1; simp only [Option.elim, shared, r2, Option.toList, map_singleton, mem_singleton] at s1; subst s1; have mm := (wh ..).1 x; have ap := r5 _ mm; have r4 := r4.1; unfold Link.fn at r4 ⊢; rw [c.cfg] at r4 ⊢
    refine ⟨d, (false, _), ?_, d1, ap, by simp [named]; exact ⟨γ, g_mem e, by simp [r2]⟩, (Λ.M γ (g_mem e)).shw (jk γ (g_mem e) r ⟨rfl, _, _, _, ap.gave wi, r4⟩) r4 (ap.gave wi)⟩
    exact me ▸ idx_hon (grp_wf Λ.wf (g_mem e)).1 mm
variable (pc : 0 < N.pace) (cx : ∀ w, Play U G w → Cx U w.chains w.best) (jk : ∀ i j, ∀ γ ∈ G.grps, ∀ r, U.act i (.addr (N.avk (N.many (L.ro γ.gp r))) j) ∧ (∃ p d b, Gave L U G p d ∧ (L.fn0 γ.gp b).fit r d = true) → Λ.J γ j)
  {Fn} (ro : ∀ w, Play U G w → Leads w Fn → ∀ h ∈ w.hosts, h.ln.edit = false → ∀ s ∈ h.shown, s.2.1 = w.now → s.1 = tipOf w.best → OnS h.st w.now)
include pc cx jk ro
theorem Ad.moved {x} (p : Play U G w) (ld : Leads w Fn) (I : Ad G w none) (c : U.word x.co) (a : move G w x = some v) (m : Mid U G z w) (n : Mid U G z v) : Ad G v none := by
  have l := n.le; have sf {u : World L.prog} (a : w.now ≤ u.now := by exact Nat.le_refl _) (b : u.recs = w.recs := by rfl) (c : u.chains = w.chains := by rfl) (d : u.snaps = w.snaps := by rfl) (e : w.acts <+: u.acts := by exact List.prefix_rfl) : Le w u :=
    ⟨a, c ▸ prefix_rfl, d ▸ fun _ => id, e, fun _ r h => ⟨r, b ▸ h, .refl r⟩⟩
  have pr {i j h} (x : j ≠ i) (k : Nat) (r) (u : w.recs[k]? = some r) (e : r.h = j) : (put w i h).recs[k]? = some r := by simp [put, u, e, x]
  have a0 := a; cases x
  case boot i _ _ _ _ _ _ _ _ co =>
    have l := (Prim.boot (U := U) a).le; obtain ⟨h, old, tok, os, -, -, -, -, li, e, -, -, e3, -⟩ := boot_k Λ a (mid_kw Λ m).1; have pa := (put_at (E := G) (h := h) li).1; have lt := (List.getElem?_eq_some_iff.1 pa).1
    obtain ⟨g, d⟩ := close_cl (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := os) lt; have em := close_em (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := os) lt
    have fm := (close_fm (E := G) (h := h) (co := co) (old := old) (tok := tok) (os := os) pa rfl).same; rw [← e] at d em fm; obtain ⟨_, er, -⟩ := em.recs; intro j t u; refine ⟨nofun, fun ed y s o q => ?_⟩; by_cases x : j = i
    · subst x; obtain ⟨_, s, -⟩ := em.arms t u y s o (le_pay l q); exact nomatch e3.2.2.1 ▸ (show _ ∈ h.armed from s)
    · rw [d.oth j x, put_inv li x] at u; exact ((I j t u).2 ed y s o (le_pay l q)).to Λ m n l rfl rfl (by unfold Tm; rw [fm.2.2.1]; exact id) fun _ _ k r _ b _ c e f _ =>
        ⟨d.rest.1 ▸ c, by have := pr (h := h) x k r e b.1; rw [er, getElem?_append_left (List.getElem?_eq_some_iff.1 this).1, this], f, nofun⟩
  case act =>
    obtain ⟨h, id, x, _, u, b, g, ac, e, sr, rfl⟩ := act_inv' (U := U) a; have mu := m.go g ((feed_fm ..).le.trans l); have hu : u.hosts = w.hosts ∧ u.now = w.now ∧ u.best = w.best := by rcases e with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    refine Ad.feed Λ (by rcases e with rfl | rfl; exact I; exact I.same Λ m mu g.1.le (t := subset_append_right ..)) mu n fun t y _ _ _ _ f => ?_
    cases f; have y0 := y; rw [hu.1] at y; cases b.symm.trans y; refine ⟨rfl, ac, fun s j e ed rd k o wh => ?_⟩; subst e
    have sl : (slp u h).shown = h.shown ∧ (slp u h).beat = h.beat := by unfold slp; split <;> exact ⟨rfl, rfl⟩
    simp only [Host.ready, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, sl, decide_eq_true_eq, hu] at rd; obtain ⟨⟨⟨⟨⟨-, bt⟩, -⟩, t, t1, t2⟩, _, t3, t4⟩, -⟩ := rd; cases t1.symm.trans t3
    refine (act_asks Λ p b ?_ (fun γ y r e => jk id j γ y r ⟨e.1 ▸ (mu.fin.ins.le mu.le).act _ _ ac, e.2⟩) (hu.2.1 ▸ ro w p ld h (mem_of_getElem? b) ed t t1 t2 t4) bt o wh).imp fun _ => .imp_right fun y r => (y r).le Λ m mu g.1.le
    simpa [Act.src] using sr
  all_goals simp only [LedgerRules.HushGames.move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at a
  case image i _ =>
    obtain ⟨s, x, rfl⟩ := a; have li := of_decide_eq_true (Option.filter_eq_some_iff.1 x).2; refine I.wk Λ m n put_le fun j t u => ?_; by_cases x : j = i
    · subst x; cases (put_at (E := G) li).1.symm.trans u; exact .inl ⟨rfl, forall_mem_map.2 fun _ _ => rfl⟩
    · exact .inr ⟨t, put_inv li x ▸ u, ⟨rfl, Nat.le_refl _, .refl⟩, fun _ _ _ => id, fun k r a b _ => pr x k r a b⟩
  case mine => obtain ⟨c, x, _, _, _, _, rfl⟩ := a; exact I.mined Λ m n (cx w p) (mem_of_find?_eq_some x) pc
  case pass => obtain ⟨_, x, rfl⟩ := a; exact I.passed Λ c m l x
  case press => subst a; exact I.ans Λ m n c
  case lose =>
    obtain ⟨_, rfl⟩ := a; refine I.wk Λ m n sf fun j g u => ?_; obtain ⟨h, u1, rfl⟩ := map_inv u; split
    exact .inl ⟨rfl, forall_mem_map.2 fun _ _ => rfl⟩; exact .inr ⟨h, u1, ⟨rfl, Nat.le_refl _, .refl⟩, fun _ _ _ => id, fun _ _ a _ _ => a⟩
  case wait => subst a; exact I.same Λ m n (sf (Nat.le_add_right ..))
  case new => obtain ⟨_, rfl⟩ := a; exact I.same Λ m n (sf (e := prefix_append ..))
  case mean => obtain ⟨_, _, rfl⟩ := a; exact I.same Λ m n sf (t := subset_append_right ..)
  case lie => subst a; exact I.same Λ m n ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, recs_app⟩ (r := fun k r u _ => by rw [getElem?_append_left (List.getElem?_eq_some_iff.1 u).1, u])
  case drop =>
    obtain ⟨_, _, rfl⟩ := a; have mu := m.go (Go.refl.soft _ (o := by rw [map_map]; exact map_congr_left fun _ _ => arms_e fun _ => by split <;> rfl)) ((feed_fm ..).le.trans l)
    refine (I.wk Λ m mu sf fun _ _ a => ?_).feed Λ mu n; obtain ⟨h, x, rfl⟩ := map_inv a
    refine .inr ⟨h, x, ⟨rfl, Nat.le_refl _, .map fun _ => by split; exact ⟨rfl, (absurd rfl ·)⟩; exact ⟨rfl, fun o _ => ⟨o, .inl rfl⟩⟩⟩, forall_mem_map.2 fun y _ o u => mem_filter.2 ⟨u, ?_⟩, fun _ _ a _ _ => a⟩
    split at o; exact absurd rfl o; simp_all
  case reply => obtain ⟨_, u, r, x, _, y, _, t, rfl⟩ := a; exact I.feed Λ m n
  case forge => obtain ⟨_, u, _, t, rfl⟩ := a; exact I.feed Λ m n
  case net => obtain ⟨y, rfl⟩ := a; exact I.feed Λ m n
  all_goals subst a; exact I.feed Λ m n
/-- liveness of every debt that is no payment -/
theorem addr_of (b : 2 ≤ L.bound.1) (p : Play U G w) (ld : Leads w Fn) (m : h ∈ w.hosts) (e : h.ln.edit = false) {a} (u : a ∈ h.armed) (x : w.pay a.id = none) : liveD G w h a := fun _ o _ _ => by
  have I : Ad G w none := p.mv (I := fun w => Leads w Fn → Ad G w none) (fun _ _ _ a => nomatch a) (fun _ _ => id) (fun w _ _ _ p i c a m n ⟨_, e⟩ k =>
    have k : Leads w Fn := fun a c r y => let ⟨t, s⟩ := m.le.chains; k a c (r ++ t) (by subst e; exact s.symm.trans (by simp [y])); (i k).moved Λ pc cx jk ro p k c a m n) ld
  obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; have := ((I j h m).2 e a u (by rw [o]; nofun) x).1; unfold Tm at this; have : L.prog.bound = L.bound := rfl; rw [this]; split <;> omega
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.addr_of
