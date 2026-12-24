import WalletProgram.StepOutputsArm
/-! The debt invariant; soft changes, answers. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} (O : Owe E Y) (w : World P) {v z : World P}
attribute [local irreducible] close feed emit
def cost (N : Net) (L p beat : Nat) : Phs → Nat | .ask r => p + r | .wait n r => max (N.pace * (n - L)) p + r | .due u r => p + (u - 1000 * beat) / 7000 + 1 + r
def Tm (L : Nat) (h : Host P) (a : Arm N) (φ : Phs) : Prop := N.pace * (L - a.t0) + cost N L (min h.passes N.pace) h.beat φ ≤ N.pace * (lim P a.top + 1) ∧ ∀ u r, φ = .due u r → 1000 * h.beat ≤ u
def Ex (h : Host P) (a : Arm N) : Prop := ∀ e ∈ a.owe, (∃ y ∈ w.acts[a.id]?, ∀ x lg u, y ≠ .pay x false lg u) ∨ ¬O.calm e ∨ e < w.best.length + N.life / 5 ∨ ¬h.kn w.best.length
def Word (p id : Nat) : Prop := (p, id) ∈ w.means ∧ ∀ r ∈ w.recs, r.id = id → r.yes = true → r.pay.isSome → r.round < w.told.count id
def Rec.opn (r : Rec P) (i id : Nat) : Prop := r.id = id ∧ r.h = i ∧ r.back = false ∧ (r.use = true ∨ r.ans = none ∧ r.pay.isSome)
structure Dr (i p : Nat) (d : O.T) (k : Nat) (bk : Bool) : Prop where
  r0 : ∃ r, w.recs[k]? = some r ∧ (r.h = i ∧ r.m = 0 ∧ r.id = O.id d ∧ r.q = O.q d ∧ r.who = some p ∧ r.lie = false ∧ r.use = true) ∧ r.back = bk ∧
    (bk = false ∧ r.ans = none ∧ r.pay.isSome ∧ Word w p (O.id d) ∨ ∃ z, r.ans = some (some z) ∧ O.Yes d z)
  rx : ∀ (j : Nat) r, w.recs[j]? = some r → r.opn i (O.id d) → j = k
  dev : ∀ co, U.word co → ∃ z y, devB E w p (O.q d) co = some (.pay z 0, y) ∧ Pay.fits { z with src := (O.pay d).src } (O.pay d) ∧ (∃ l, z.lab = some (true, l) ∧ named E w p (O.pay d).src (true, l)) ∧ O.Yes d y
  act : ∃ lg u, w.acts[O.id d]? = some (.pay (O.pay d) false lg u)
structure Dh (h : Host P) (a : Arm N) (d : O.T) (X : Phs → Chain N → Prop) : Prop where
  (the : The h.armed a) (arm : a.id = O.id d ∧ a.owe = some (O.e d) ∧ a.tx = some (P.about (O.q d)) ∧ 0 ∈ a.ms) (hst : (O.id d, P.about (O.q d)) ∈ h.ln.know ∧ 0 ∈ h.on ∧ h.shown.isSome ∧ h.kn w.best.length)
  num : O.e d ≤ O.l0 d + N.life ∧ w.best.length + N.life / 5 ≤ O.e d ∧ a.t0 ≤ w.best.length ∧ N.pace * (w.best.length - a.t0) + min h.passes N.pace < N.pace * (lim P a.top + 1)
  sn : O.Seen h.st h.beat
  due : ∀ s, s <:+ w.best → O.l0 d ≤ s.length → O.Due d s
  ph : ∃ φ c, O.Ph d h.st w.now (sigOk E w [·]) a.top φ ∧ Y.Lit h.st c ∧ c <:+ w.best ∧ O.l0 d ≤ c.length ∧ (w.now ≤ h.beat + 7 → Tm w.best.length h a φ) ∧ X φ c
def Host.xv (h : Host P) := (h.st, h.on, h.beat, h.passes)
abbrev Xs (P : Prog N) := P.St × List Nat × Nat × Nat → Nat → Nat → Bool → Phs → Chain N → Prop
def Jh (X : Xs P) (j : Nat) (h : Host P) (id : Nat) : Prop := (∀ a ∈ h.armed, a.id = id → Ex O w h a) ∨ ∃ a d k bk, a.id = id ∧ Dr O w j h.own d k bk ∧ Dh O w h a d (X h.xv a.t0 k bk)
def Jw (X : Nat → Xs P) : Prop := ∀ j h, w.hosts[j]? = some h → h.grp = none → h.ln.edit = false → ∀ id, O.tk id → Jh O w (X j) j h id
def X0 : Xs P := fun _ _ _ bk φ _ => ∀ r, φ = .ask r → bk = false
variable {O w} {h g : Host P} {a b : Arm N} {d : O.T} {i p k : Nat} {bk : Bool} {co : N.I}
theorem Le.act' (x : Le w v) {i : Nat} {a} (h : w.acts[i]? = some a) : v.acts[i]? = some a := by
  obtain ⟨l, e⟩ := x.acts; rw [← e, getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem Le.ans (x : Le w v) {r} (m : r ∈ w.recs) (n : r.ans ≠ none) : ∃ t ∈ v.recs, t.ans = r.ans ∧ t.who = r.who ∧ t.q = r.q := let ⟨t, u, y⟩ := x.mem m; ⟨t, u, congrArg (·.ans) (y.2 n), congrArg (·.who) (y.2 n), congrArg (·.q) (y.2 n)⟩
theorem Le.sig' (x : Le w v) (s) (h : sigOk E w [s] = true) : sigOk E v [s] = true := by
  simp only [sigOk, all_eq_true, Bool.or_eq_true, contains_iff_mem, World.issued, mem_flatMap] at h ⊢
  exact fun y m => (h y m).imp_left fun ⟨r, a, b⟩ => let ⟨t, u, e, _⟩ := x.ans a (by rintro e; simp [e] at b); ⟨t, u, e ▸ b⟩
theorem Le.dev (x : Le w v) {q y} (h : devB E w p q co = some y) : devB E v p q co = some y := by
  obtain ⟨s, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h; refine Option.bind_eq_some_iff.2 ⟨s, a, Option.ite_none_right_eq_some.2 ⟨?_, h⟩⟩
  simp only [all_eq_true, Bool.or_eq_true, any_eq_true] at c ⊢; exact fun t m => (c t m).imp_right fun ⟨r, a, b⟩ => let ⟨t, u, e1, e2, e3⟩ := x.ans a (by rintro e; simp [e] at b); ⟨t, u, by rwa [e1, e2, e3]⟩
theorem Ex.to (x : Ex O w h a) (l : Le w v) (n : w.best.length ≤ v.best.length) (u : g.upto = h.upto) (e : b.id = a.id ∧ (b.owe = none ∨ b.owe = a.owe)) : Ex O v g b := fun y m => by
  rcases e.2 with t | t <;> rw [t] at m; cases m; exact (x y m).imp (fun ⟨y, p, q⟩ => ⟨y, e.1 ▸ l.act' p, q⟩) (.imp_right (.imp (by omega) (by unfold Host.kn; omega)))
theorem Dr.asked (x : Dr O w i p d k bk) : w.asked (O.id d) (P.about (O.q d)) = true := let ⟨r, a, b, _⟩ := x.r0; any_eq_true.2 ⟨r, mem_of_getElem? a, by simp [b]⟩
theorem Dr.to (x : Dr O w i p d k bk) (l : Le w v) (a : ∀ r, w.recs[k]? = some r → r.h = i → v.recs[k]? = some r) (b : ∀ (j : Nat) r, v.recs[j]? = some r → r.opn i (O.id d) → ∃ t, w.recs[j]? = some t ∧ t.opn i (O.id d))
    (c : Word w p (O.id d) → Word v p (O.id d)) : Dr O v i p d k bk :=
  ⟨x.r0.imp fun r y => ⟨a r y.1 y.2.1.1, y.2.1, y.2.2.1, y.2.2.2.imp_left (.imp_right (.imp_right (.imp_right c)))⟩, fun j r m o => let ⟨t, u, y⟩ := b j r m o; x.rx j t u y,
    fun c u => let ⟨z, y, s, t⟩ := x.dev c u; ⟨z, y, l.dev s, t⟩, let ⟨_, _, e⟩ := x.act; ⟨_, _, l.act' e⟩⟩
theorem Dr.app (x : Dr O w i p d k bk) (l : Le w v) {t} (e : v.recs = w.recs ++ t) (a : ∀ r ∈ t, r.ans = none ∧ ¬r.opn i (O.id d)) (m : (p, O.id d) ∈ w.means → (p, O.id d) ∈ v.means) (c : w.told.count (O.id d) ≤ v.told.count (O.id d)) : Dr O v i p d k bk :=
  x.to l (fun r y _ => by rw [e, getElem?_append_left (List.getElem?_eq_some_iff.1 y).1, y]) (fun j r y o => by rw [e, getElem?_append] at y; split at y; exact ⟨r, y, o⟩; exact absurd o (a r (mem_of_getElem? y)).2)
    fun y => ⟨m y.1, fun r u s o q => (mem_append.1 (e ▸ u)).elim (fun u => Nat.lt_of_lt_of_le (y.2 r u s o q) c) fun u => by simp [Rec.yes, (a r u).1] at o⟩
theorem cost_le {L p q t} (l : p ≤ q) : ∀ φ, cost N L p t φ ≤ cost N L q t φ := fun φ => by cases φ <;> simp only [cost] <;> omega
theorem Dh.to {X X'} (x : Dh O w h a d X) (l : Le w v) (e : v.best = w.best) (s : g.sm = h.sm) (t : The g.armed b) (q : { b with t0 := a.t0 } = a) (n : a.t0 ≤ b.t0 ∧ b.t0 ≤ w.best.length)
    (o : h.ln.know ⊆ g.ln.know ∧ g.on = h.on ∧ g.beat = h.beat ∧ g.passes ≤ h.passes) (y : ∀ φ c, X φ c → X' φ c) : Dh O v g b d X' := by
  simp only [Host.sm, Prod.mk.injEq] at s; have m := Nat.mul_le_mul_left N.pace (show w.best.length - b.t0 ≤ w.best.length - a.t0 by omega); have tp : b.top = a.top := congrArg (·.top) q
  obtain ⟨φ, c, p1, p2, p3, p4, p5, p6⟩ := x.ph; have := x.num; have ln := l.now
  refine ⟨t, by have := x.arm; rwa [← q] at this, by simpa only [Host.kn, s, o.2.1, e] using x.hst.imp_left (o.1 ·), by rw [e, tp]; omega, s.1 ▸ o.2.2.1 ▸ x.sn, e ▸ x.due, φ, c, s.1 ▸ tp ▸ O.mono ln l.sig' p1, s.1 ▸ p2, e ▸ p3, p4, fun u => ?_, y _ _ p6⟩
  have := p5 (by omega); unfold Tm at this ⊢; rw [e, tp, o.2.2.1]; exact ⟨Nat.le_trans (Nat.add_le_add m (cost_le (by omega) φ)) this.1, this.2⟩
theorem Jw.map {X X'} (J : Jw O w X) (l : Le w v) (n : w.best.length ≤ v.best.length) (f : ∀ (j : Nat) g, v.hosts[j]? = some g → (∀ b ∈ g.armed, b.owe = none) ∨ ∃ h F, w.hosts[j]? = some h ∧ g.sm = h.sm ∧ g.armed = h.armed.map F ∧
    (∀ a, (F a).id = a.id ∧ ((F a).owe = none ∨ (F a).owe = a.owe)) ∧ ∀ a d k bk, h.grp = none → h.ln.edit = false → The g.armed (F a) → Dr O w j h.own d k bk → Dh O w h a d (X j h.xv a.t0 k bk) →
      Ex O v g (F a) ∨ ∃ bk, Dr O v j h.own d k bk ∧ Dh O v g (F a) d (X' j g.xv (F a).t0 k bk)) : Jw O v X' := fun j g m u e id tk => by
  rcases f j g m with y | ⟨h, F, x, s, t, y, c⟩; exact .inl fun a m _ _ q => by simp [y a m] at q
  simp only [Host.sm, Prod.mk.injEq] at s; rw [s.2.2.1] at u; rw [s.2.2.2.2.2.1] at e; rcases J j h x u e id tk with o | ⟨a, d, k, bk, rfl, o1, o2⟩
  · exact .inl fun b m q => by obtain ⟨a, m', rfl⟩ := mem_map.1 (t ▸ m); exact (o a m' ((y a).1 ▸ q)).to l n s.2.2.2.2.1 (y a)
  · have th := t ▸ o2.the.map fun a => (y a).1
    exact (c a d k bk u e th o1 o2).imp (fun o b m q => th.2 b m (q.trans (y a).1.symm) ▸ o) fun ⟨bk, o⟩ => ⟨_, d, k, bk, (y a).1, s.2.1 ▸ o.1, o.2⟩
/-- soft change: hosts and best chain stay, unanswered back records are appended, means and told counts only grow; the invariant holds -/
theorem Jw.soft {X} (J : Jw O w X) (l : Le w v) (e : v.best = w.best) (s : v.hosts = w.hosts) {t} (r : v.recs = w.recs ++ t) (a : ∀ r ∈ t, r.ans = none ∧ r.back = true) (m : w.means ⊆ v.means) (c : ∀ i, w.told.count i ≤ v.told.count i) : Jw O v X :=
  J.map l (e ▸ Nat.le_refl _) fun _ g u => .inr ⟨g, id, s ▸ u, rfl, by simp, fun _ => ⟨rfl, .inr rfl⟩, fun _ _ _ bk _ _ t x y => .inr ⟨bk, x.app l r (fun r u => ⟨(a r u).1, fun o => by simp [Rec.opn, (a r u).2] at o⟩) (m ·) (c _),
    y.to l e rfl t rfl ⟨Nat.le_refl _, y.num.2.2.1⟩ ⟨fun _ => id, rfl, rfl, Nat.le_refl _⟩ fun _ _ => id⟩⟩
def useOf (y : Option (Scr N.I × P.Rep × Sigs N.I)) : Bool := y.any fun | (.pay .., _) | (.addr .., _) => true | _ => false
theorem answer_inv {no} : answer E w k co no = w ∨ ∃ r p, w.recs[k]? = some r ∧ r.who = some p ∧ r.ans = none ∧ let v := answer E w k co no; let d := devB E w p r.q co; let y := d.filter fun y => !no && approves E w p r.id y.1
    v.recs = w.recs.set k { r with scr := d.map (·.1), ans := some (y.map (·.2)), no := d.isSome && no, round := w.told.count r.id } ∧ v.means = (if useOf y then w.means.filter (· != (p, r.id)) else w.means) ∧ v.told = w.told ∧
    v.hosts = w.hosts.zipIdx.map fun (h, i) => if no && !r.back && i == r.h then { h.reset with on := h.on.filter (r.pay.isSome || · != r.m) } else h.arms fun a =>
      if useOf y && a.id == r.id && (r.pay.isSome || r.lie || p == h.own) && (r.lie || r.back || i != r.h || r.pay.isNone) then { a with owe := none } else a := by
  unfold answer; split; exact .inl rfl; split; exact .inl rfl
  rename_i r a _ p e; obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e; simp only [ring_def]; exact .inr ⟨r, p, a, e1, by simpa using e2, rfl, rfl, trivial, rfl⟩
end LedgerRules.HushGames
