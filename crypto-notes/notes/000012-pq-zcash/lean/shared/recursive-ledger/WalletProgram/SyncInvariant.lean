import WalletProgram.MoveInduction
/-! The sync invariant of the world, and how one input or one soft change keeps it. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} (E : Env N) (Y : Sync U) (κ : Nat × Option Nat × Nat → Y.K) (w : World P) {v z : World P}
attribute [local irreducible] close feed emit answer
def Host.tri (h : Host P) := (h.own, h.grp, h.born)
def Host.sm (h : Host P) := (h.st, h.own, h.grp, h.born, h.upto, h.ln.edit, h.shown)
def Host.kn (h : Host P) (l : Nat) : Prop := h.upto = 0 ∨ l + 1 < h.upto
def Kf : Prop := (∀ s ∈ w.snaps, ∀ k ∈ Y.key s.st, k = κ s.tri) ∧ Leads w Y.Fine
def Sole : Prop := ∀ c ∈ w.chains, c.length = w.best.length → c = w.best
structure Bs (h : Host P) : Prop where
  v : Y.V w.chains w.now h.st
  cf : (Y.cfg h.st).grp = (h.g E).map (fun g => (g.label, g.t, g.mem.length)) ∧ (Y.cfg h.st).born = h.born ∧ (Y.cfg h.st).upto = h.upto
  num : h.fair ≤ need P w.best.length ∧ h.beat ≤ w.now
def Far (h : Host P) (n : Nat) : Prop := P.bound.2 * (h.fair + 1) ≤ n + P.bound.2 * P.bound.1
def Num (h : Host P) (n : Nat) : Prop := P.bound.2 * h.fair ≤ n + P.bound.2 * P.bound.1 + 1 ∧ (Y.key h.st = none → Far h n)
structure Pot (h : Host P) (n : Nat) : Prop where
  (g : Y.G w.chains (κ h.tri) h.st n) (num : Num Y h n)
  sh : ∀ s ∈ h.shown, s.2.1 ≤ w.now ∧ (s.2.1 = w.now → Y.Warm h.st w.now) ∧ ∃ c ∈ w.chains, tipOf c = s.1 ∧ ∃ d ∈ w.chains, Y.Lit h.st d ∧ (c.length < d.length ∨ c = d ∧ (s.2.1 = w.now → Y.On h.st w.now))
def Un (h : Host P) : Prop := (need P w.best.length ≤ h.fair → Sole w) ∧ ∃ s ∈ w.snaps, s.st = h.st
structure Iw (X : Nat → Host P → Nat → Prop) : Prop where
  files : ∀ f ∈ w.files, Y.F w.chains f
  snaps : ∀ s ∈ w.snaps, Bs E Y w s ∧ (s.ln.edit = false → ∃ n, Pot Y κ w s n)
  hosts : ∀ j h, w.hosts[j]? = some h → Bs E Y w h ∧ Un w h ∧ (h.ln.edit = false → ∃ n, Pot Y κ w h n ∧ X j h n)
/-- what the program's step gives -/
structure Stp (x : In N P.Msg P.Req P.Rep) (h g : Host P) (n m : Nat) : Prop where
  (le : n ≤ m ∧ m ≤ w.best.length) (key : (Y.key h.st).isSome → Y.key g.st = Y.key h.st) (num : g.fair ≤ h.fair ∧ g.passes ≤ h.passes)
  gain : ∀ y j, Y.Aim w.best h.st y j → x = netIn (P.serve w.best y) → min w.best.length (j + P.bound.2 + N.life + 1) ≤ m
  cur : (Y.key g.st).isSome → (∃ y ∈ g.gets, Y.Cur g.st y) ∨ x ≠ .tick ∧ (Y.key h.st).isSome ∧ ∀ y ∈ h.gets, Y.Cur h.st y → y ∈ g.gets ∧ Y.Cur g.st y
  aim : ∀ y j, Y.Aim w.best h.st y j → (x = netIn ((P.news w.best).1, [], (P.news w.best).2) ∨ ∃ u, x = netIn (P.serve w.best u)) → Y.Aim w.best g.st y j
  lit : ∀ c, Y.Lit h.st c → (∃ d ∈ w.chains, c.length < d.length ∧ Y.Lit g.st d) ∨ Y.Lit g.st c ∧ (Y.On h.st w.now ∨ x = .stale ∧ h.kn c.length → Y.On g.st w.now)
  top : Y.Lit h.st w.best → Y.Lit g.st w.best ∧ (Y.On h.st w.now ∨ x = .stale ∧ h.kn w.best.length → Y.On g.st w.now) ∧
    (g.shown = h.shown ∧ ¬(Y.On h.st w.now ∧ x = .look) ∨ ∃ a b, g.shown = some (tipOf w.best, w.now, a, b))
variable {E Y κ w} {X X' : Nat → Host P → Nat → Prop} {h g : Host P} {n : Nat}
theorem Kf.le (k : Kf Y κ v) (l : Le w v) : Kf Y κ w := ⟨fun s u => k.1 s (l.snaps u), fun a c r e => let ⟨t, y⟩ := l.chains; k.2 a c (r ++ t) (by simp [← y, e])⟩
theorem Mid.fine {F} (m : Mid U E z w) (f : E.wf = true) (k : Leads w F) : F w.best := by
  obtain ⟨⟨-, l, r, a, b⟩, -⟩ := m.ind (I := fun w => (∀ e ∈ w.chains, weight e ≤ weight w.best) ∧ ∃ l r, w.chains = l ++ w.best :: r ∧ ∀ d ∈ l, weight d < weight w.best) f ⟨by simp, [], [], rfl, by simp⟩ fun w v _ i _ p _ _ => by
    cases p with
    | soft a => rwa [a.same.1, a.same.2.1] | feed => rwa [(feed_fm ..).same.2.1, (feed_fm ..).same.2.2.1] | answer => rwa [answer_eq.1.2.1, answer_eq.1.2.2.1]
    | @boot _ j _ _ _ _ _ _ _ _ co h => obtain ⟨g, o, k, os, l, e⟩ := boot_inv h; have := (close_fm (E := E) (h := g) (co := co) (old := o) (tok := k) (os := os) (put_at (E := E) (h := g) l).1 rfl).same; rw [← e] at this; rwa [this.2.1, this.2.2.1]
    | mine =>
      rw [mine_e.1.2.1, mine_e.1.2.2.1]; obtain ⟨i, l, r, a, b⟩ := i; refine ⟨fun e m => ?_, ?_⟩; rcases mem_append.1 m with m | m; have := i e m; split <;> omega; cases mem_singleton.1 m; split <;> omega
      split; exact ⟨_, [], rfl, fun d m => by have := i d m; omega⟩; exact ⟨l, r ++ _, by rw [a, append_assoc]; rfl, b⟩
  exact k l _ r a b
theorem need_mono {a b} (l : a ≤ b) : need P a ≤ need P b := Nat.add_le_add_left (Nat.div_le_div_right l) _
theorem Far.le {m} (a : Far h n) (l : n ≤ m) (f : g.fair ≤ h.fair) : Far g m := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_trans a (by omega))
theorem Num.le {m} (a : Num Y h n) (l : n ≤ m) (f : g.fair ≤ h.fair) (k : Y.key g.st = none → Y.key h.st = none) : Num Y g m :=
  ⟨Nat.le_trans (Nat.mul_le_mul_left _ f) (Nat.le_trans a.1 (by omega)), fun u => (a.2 (k u)).le l f⟩
theorem Bs.to (a : Bs E Y w h) (c : w.chains ⊆ v.chains) (t : w.now ≤ v.now) (s : g.sm = h.sm) (f : g.fair ≤ need P v.best.length ∧ g.beat ≤ v.now) : Bs E Y v g := by
  simp only [Host.sm, Prod.mk.injEq] at s; exact ⟨s.1 ▸ (Y.mono c t).1 _ a.v, by simpa only [Host.g, s] using a.cf, f⟩
theorem Pot.to (a : Pot Y κ w h n) (c : w.chains ⊆ v.chains) (t : w.now ≤ v.now) (s : g.sm = h.sm) (f : Num Y g n) : Pot Y κ v g n := by
  simp only [Host.sm, Prod.mk.injEq] at s; refine ⟨by simpa only [Host.tri, s] using (Y.mono c t).2.2 _ _ _ a.g, f, fun y m => ?_⟩
  rw [s.2.2.2.2.2.2] at m; obtain ⟨p, q, d, r, e, u, x, o, k⟩ := a.sh y m; rw [s.1]
  exact ⟨by omega, fun j => (show w.now = v.now by omega) ▸ q (by omega), d, c r, e, u, c x, o, k.imp_right fun i => ⟨i.1, fun j => by have := i.2 (by omega); rwa [show w.now = v.now by omega] at this⟩⟩
theorem Iw.old (I : Iw E Y κ w X) (c : w.chains ⊆ v.chains) (t : w.now ≤ v.now) (l : w.best.length ≤ v.best.length) : (∀ f ∈ w.files, Y.F v.chains f) ∧ ∀ s ∈ w.snaps, Bs E Y v s ∧ (s.ln.edit = false → ∃ n, Pot Y κ v s n) :=
  ⟨fun f m => (Y.mono c t).2.1 _ (I.files f m), fun s m => (I.snaps s m).imp (fun a => a.to c t rfl ⟨Nat.le_trans a.num.1 (need_mono l), Nat.le_trans a.num.2 t⟩) fun a e => (a e).imp fun _ b => b.to c t rfl b.num⟩
theorem Iw.map (I : Iw E Y κ w X) (c : w.chains ⊆ v.chains) (t : w.now ≤ v.now) (l : w.best.length ≤ v.best.length) (s : v.snaps = w.snaps ∧ v.files = w.files)
    (f : ∀ j g, v.hosts[j]? = some g → ∃ h, w.hosts[j]? = some h ∧ g.sm = h.sm ∧ (Bs E Y w h → Un w h → (g.fair ≤ need P v.best.length ∧ g.beat ≤ v.now) ∧ (need P v.best.length ≤ g.fair → Sole v) ∧
      ∀ n, Pot Y κ w h n → X j h n → Num Y g n ∧ X' j g n)) : Iw E Y κ v X' := ⟨s.2 ▸ (I.old c t l).1, s.1 ▸ (I.old c t l).2, fun j g m => by
  obtain ⟨h, a, e, b⟩ := f j g m; obtain ⟨p, q, r⟩ := I.hosts j h a; obtain ⟨b1, b2, b3⟩ := b p q
  exact ⟨p.to c t e b1, ⟨b2, by rw [s.1, show g.st = h.st from congrArg (·.1) e]; exact q.2⟩, fun u => let ⟨n, x, y⟩ := r ((congrArg (·.2.2.2.2.2.1) e).symm.trans u); ⟨n, x.to c t e (b3 n x y).1, (b3 n x y).2⟩⟩⟩
/-- a host that only lost claims -/
structure Wk (h g : Host P) : Prop where (sm : g.sm = h.sm) (fix : g.gets = h.gets ∧ g.beat = h.beat) (num : g.fair ≤ h.fair ∧ g.passes ≤ h.passes) (on : h.on = [] → g.on = [])
theorem Wk.refl : Wk h h := ⟨rfl, ⟨rfl, rfl⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, id⟩
theorem Wk.st (a : Wk h g) : g.st = h.st := congrArg (·.1) a.sm
theorem Iw.wk (I : Iw E Y κ w X) (s : w.now ≤ v.now ∧ v.chains = w.chains ∧ v.best = w.best ∧ v.snaps = w.snaps ∧ v.files = w.files)
    (f : ∀ (j : Nat) g, v.hosts[j]? = some g → ∃ h, w.hosts[j]? = some h ∧ Wk h g) (x : ∀ j h g n, Wk h g → X j h n → X j g n) : Iw E Y κ v X :=
  I.map (s.2.1 ▸ fun _ => id) s.1 (s.2.2.1 ▸ Nat.le_refl _) s.2.2.2 fun j g m => let ⟨h, a, k⟩ := f j g m; ⟨h, a, k.sm, fun p q => by
    unfold Sole; rw [s.2.1, s.2.2.1, k.fix.2]; exact ⟨⟨Nat.le_trans k.num.1 p.num.1, Nat.le_trans p.num.2 s.1⟩, fun u => q.1 (Nat.le_trans u k.num.1), fun n y o => ⟨y.num.le (Nat.le_refl _) k.num.1 (k.st ▸ id), x _ _ _ _ k o⟩⟩⟩
theorem answer_wk {k co no} (j : Nat) (g) (m : (answer E w k co no).hosts[j]? = some g) : ∃ h, w.hosts[j]? = some h ∧ Wk h g := by
  unfold answer at m; split at m; exact ⟨g, m, .refl⟩; split at m; exact ⟨g, m, .refl⟩
  simp only [ring_def, getElem?_map, getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at m; obtain ⟨h, a, rfl⟩ := m; refine ⟨h, a, ?_⟩; simp only [Function.comp]
  split; exact ⟨rfl, ⟨rfl, rfl⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩, fun e => by simp [e]⟩; exact ⟨rfl, ⟨rfl, rfl⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, id⟩
theorem Iw.answer {k co no} (I : Iw E Y κ w X) (x : ∀ j h g n, Wk h g → X j h n → X j g n) : Iw E Y κ (answer E w k co no) X :=
  have a := (answer_eq (E := E) (w := w) (k := k) (co := co) (no := no)).1; I.wk ⟨Nat.le_of_eq a.1.symm, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩ answer_wk x
theorem at_inv {i f j} (m : (w.at i f).hosts[j]? = some g) : ∃ h, w.hosts[j]? = some h ∧ g = if i = j then f h else h := by
  simp only [World.at, getElem?_modify] at m; obtain ⟨h, a, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨h, a, rfl⟩
theorem heard_of {hs pf} (a : heardOk w hs pf = true) : ∀ y ∈ hs, ∃ b c, b :: c ∈ w.chains ∧ N.hdr b = y := fun y m => by
  obtain ⟨c, u, e⟩ := any_eq_true.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 a).1 y m); cases c; cases e; exact ⟨_, _, u, by simpa using e⟩
variable (f : E.wf = true) (q : U.Uq) (kf : Kf Y κ z)
include f q kf
theorem Iw.feed {i co x} (I : Iw E Y κ w X) (m : Mid U E z w) (l : Le (feed E i co w x) z) (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk w hs pf = true) (o : ∀ j, j ≠ i → ∀ h n, X j h n → X' j h n)
    (s : ∀ h g n k, w.hosts[i]? = some h → Fed i co x w (feed E i co w x) h g → Heard U w.chains x → Bs E Y w h → Un w h → Pot Y κ w h n → Pot Y κ (feed E i co w x) g k → Stp Y w x h g n k → X i h n → X' i g k) : Iw E Y κ (feed E i co w x) X' := by
  cases a : w.hosts[i]? with
  | none => rw [show LedgerRules.HushGames.feed E i co w x = w by unfold LedgerRules.HushGames.feed; rw [a]]; exact ⟨I.files, I.snaps, fun j h u => (I.hosts j h u).imp_right (.imp_right fun r e => (r e).imp fun n y => ⟨y.1, o j (by rintro rfl; simp [a] at u) _ _ y.2⟩)⟩
  | some h =>
  obtain ⟨g, d⟩ := feed_fed (E := E) (co := co) (x := x) a; have sm := (feed_fm (E := E) i co w x).same; generalize LedgerRules.HushGames.feed E i co w x = v at *
  have cx := m.cx f q Y.wt; obtain ⟨b, u, r⟩ := I.hosts i h a; have gz : g ∈ z.snaps := l.snaps (by simp [d.snaps])
  have he : Heard U w.chains x := by cases x <;> first | trivial | exact ⟨(m.fin.ins.st g gz).2 _ _ _ _ _ _ (d.pub _ _ _ _ rfl), heard_of (hd _ _ _ _ rfl)⟩
  obtain ⟨s1, s2, s3, s4⟩ := Y.step co x cx b.v (let ⟨s, y, e⟩ := u.2; e ▸ (m.fin.ins.st s (m.le.snaps y)).1) he; rw [← d.st] at s1 s2 s3 s4
  have nm : g.fair ≤ h.fair ∧ g.passes ≤ h.passes := by have := d.fair; split at this <;> simp only [Prod.mk.injEq] at this <;> omega
  have bg : Bs E Y v g := ⟨by rwa [sm.1, sm.2.1], by simpa only [s2, Host.g, d.cfg] using b.cf, by rw [sm.1, sm.2.2.1, d.fix.1]; exact ⟨Nat.le_trans nm.1 b.num.1, b.num.2⟩⟩
  have tr : g.tri = h.tri := by simp only [Host.tri, d.cfg]
  have pg (e : g.ln.edit = false) : ∃ k, Pot Y κ v g k ∧ X' i g k := by
    obtain ⟨n, p, y⟩ := r (d.ln.1 ▸ e); obtain ⟨⟨k, t1, t2, t3⟩, t4, t5, t6, t7, t8, t9⟩ := s4 _ n p.g (tr ▸ kf.1 g gz); rw [b.cf.2.2] at t8
    have pk : Pot Y κ v g k := ⟨by rwa [sm.2.1, tr], p.num.le t1 nm.1 fun e => by cases e' : Y.key h.st; rfl; simp [s3, e'] at e, fun y e => by
      rw [sm.1, sm.2.1]; rcases d.shown with j | ⟨_, _, _, j, j'⟩ <;> rw [Option.mem_def] at e
      · obtain ⟨a1, a2, c, a3, a4, c', a5, a6, a7⟩ := p.sh y (j.1 ▸ e); refine ⟨a1, fun t => t5 (a2 t), c, a3, a4, ?_⟩
        rcases t8 _ a6 with ⟨c2, b1, b2, b3⟩ | b1; exact ⟨c2, b1, b3, .inl (by rcases a7 with a7 | ⟨rfl, -⟩ <;> omega)⟩; exact ⟨c', a5, b1.1, a7.imp_right (.imp_right fun a t => b1.2 (.inl (a t)))⟩
      · cases j.symm.trans e; obtain ⟨a1, a2, c, a3, a4, a5⟩ := t4 _ j'; exact ⟨Nat.le_refl _, fun _ => a2, c, a3, a5.symm, c, a3, a4, .inr ⟨rfl, fun _ => a1⟩⟩⟩
    refine ⟨k, pk, s h g n k a d he b u p pk ⟨⟨t1, (Y.le cx s1 _ _ t2).1⟩, s3, nm, t3, fun e => (t6 e).imp (fun ⟨y, a, b⟩ => ⟨y, (d.gets y).2 (.inr a), b⟩) fun a => ⟨a.1, a.2.1, fun y j c => ⟨(d.gets y).2 (.inl j), a.2.2 y c⟩⟩, t7, t8, fun e => ?_⟩ y⟩
    rcases t8 _ e with ⟨c, b1, b2, -⟩ | b1; have := cx.long c b1; omega
    refine ⟨b1.1, b1.2, d.shown.imp (fun j => ⟨j.1, fun t => let ⟨u, t⟩ := t9 t.1 t.2; j.2 u t⟩) fun ⟨_, a, b, j, j'⟩ => ?_⟩
    obtain ⟨-, -, c, -, a4, rfl⟩ := t4 _ j'; exact ⟨a, b, by rw [j, ← (Y.lit a4).1, (Y.lit b1.1).1]⟩
  have c : w.chains ⊆ v.chains := sm.2.1 ▸ fun _ => id
  have t := Nat.le_of_eq sm.1.symm; obtain ⟨o1, o2⟩ := I.old c t (sm.2.2.1 ▸ Nat.le_refl _)
  have un {h g : Host P} (u : Un w h) (e : g.fair ≤ h.fair) : need P v.best.length ≤ g.fair → Sole v := by unfold Sole; rw [sm.2.1, sm.2.2.1]; exact fun t => u.1 (Nat.le_trans t e)
  refine ⟨fun y e => (mem_append.1 (d.files ▸ e)).elim (o1 y) (Y.disk bg.v y), fun y e => (mem_append.1 (d.snaps ▸ e)).elim (o2 y) fun e => mem_singleton.1 e ▸ ⟨bg, fun e => (pg e).imp fun _ => And.left⟩, fun j y e => ?_⟩
  by_cases ji : j = i
  · subst ji; cases d.new.symm.trans e; exact ⟨bg, ⟨un u nm.1, g, by simp [d.snaps], rfl⟩, pg⟩
  · obtain ⟨b, u, r⟩ := I.hosts j y (d.oth j ji ▸ e)
    exact ⟨b.to c t rfl (by rw [sm.1, sm.2.2.1]; exact b.num), ⟨un u (Nat.le_refl _), u.2.imp fun _ s => ⟨by simp [d.snaps, s.1], s.2⟩⟩, fun e => (r e).imp fun n p => ⟨p.1.to c t rfl p.1.num, o j ji _ _ p.2⟩⟩
end LedgerRules.HushGames
