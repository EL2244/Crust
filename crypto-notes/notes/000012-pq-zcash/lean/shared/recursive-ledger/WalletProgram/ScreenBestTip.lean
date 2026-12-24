import WalletProgram.SyncInvariant
/-! Liveness of the screen at the best tip. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} (Y : Sync U) {κ : Nat × Option Nat × Nat → Y.K} {w v z : World P}
attribute [local irreducible] close feed emit answer
def Cu (h : Host P) : Prop := (Y.key h.st).isSome → (∃ y ∈ h.gets, Y.Cur h.st y) ∨ h.on = [] ∧ h.fair = 0
structure Ho (b : Chain N) (h : Host P) (n : Nat) : Prop where
  (far : 0 < h.passes → n = b.length ∨ Far h n) (cu : Cu Y h)
  see : 0 < h.passes → need P b.length ≤ h.fair → h.kn b.length → b ≠ [] → Y.Lit h.st b ∧ ∃ s ∈ h.shown, s.1 = tipOf b ∧ h.beat ≤ s.2.1
def Xi (b : Chain N) (i : Nat) (S : Host P → Nat → Prop) (j : Nat) (h : Host P) (n : Nat) : Prop := (j = i → S h n) ∧ (j ≠ i → Ho Y b h n)
/-- inside a pass that began at h0 with n0 blocks read; l: requests still to serve -/
def S1 (b : Chain N) (h0 : Host P) (n0 : Nat) (l : List P.Get) (h : Host P) (n : Nat) : Prop := (n0 ≤ n ∧ h.fair ≤ h0.fair ∧ h.upto = h0.upto ∧ h0.ln.edit = false) ∧
  ((Y.key h0.st).isSome → (∃ y ∈ h0.gets, Y.Cur h0.st y) → (Y.key h.st).isSome ∧ (min b.length (n0 + P.bound.2 + N.life + 1) ≤ n ∨ ∃ y ∈ l, Y.Aim b h.st y n0))
variable {Y} {b : Chain N} {h g h0 : Host P} {n n0 k i : Nat} {S S' : Host P → Nat → Prop} {co : N.I}
theorem Ho.wk (a : Wk h g) (o : Ho Y b h n) : Ho Y b g n := by
  have s := a.sm; have m := a.num; simp only [Host.sm, Prod.mk.injEq] at s
  exact ⟨fun p => (o.far (by omega)).imp_right (·.le (Nat.le_refl _) m.1), by unfold Cu; rw [s.1, a.fix.1]; exact fun e => (o.cu e).imp_right fun x => ⟨a.on x.1, by omega⟩,
    fun p q => by simpa only [Host.kn, s, a.fix.2] using o.see (by omega) (by omega)⟩
theorem Xi.wk (s : ∀ h g n, Wk h g → S h n → S g n) (j h g n) (a : Wk h g) (x : Xi Y b i S j h n) : Xi Y b i S j g n := ⟨fun e => s _ _ _ a (x.1 e), fun e => (x.2 e).wk a⟩
theorem S1.wk {l} (h g n) (a : Wk h g) (x : S1 Y b h0 n0 l h n) : S1 Y b h0 n0 l g n := ⟨⟨x.1.1, Nat.le_trans a.num.1 x.1.2.1, (congrArg (·.2.2.2.2.1) a.sm).trans x.1.2.2.1, x.1.2.2.2⟩, a.st ▸ x.2⟩
theorem Ho.fed {x} (d : Fed i co x w v h g) (u : Bs E Y w h) (s : Stp Y w x h g n k) (o : Ho Y w.best h n) : Ho Y w.best g k := by
  have := s.le; have := s.num
  refine ⟨fun p => (o.far (by omega)).imp (by omega) (·.le s.le.1 s.num.1), fun e => (s.cur e).elim .inl fun a => (o.cu a.2.1).imp (fun ⟨y, p, q⟩ => ⟨y, a.2.2 y p q⟩) fun c => ⟨d.fix.2.1 ▸ c.1, by omega⟩, fun p q r t => ?_⟩
  obtain ⟨a, c⟩ := o.see (by omega) (by omega) (by simpa only [Host.kn, d.cfg] using r) t; obtain ⟨a1, -, a2 | ⟨_, _, a2⟩⟩ := s.top a <;> rw [d.fix.1]
  exact ⟨a1, a2.1 ▸ c⟩; exact ⟨a1, _, a2, rfl, u.num.2⟩
theorem S1.fed {x l r} (d : Fed i co x w v h g) (s : Stp Y w x h g n k) (o : S1 Y w.best h0 n0 l h n)
    (a : ∀ y ∈ l, x = netIn (P.serve w.best y) ∨ y ∈ r ∧ (x = netIn ((P.news w.best).1, [], (P.news w.best).2) ∨ ∃ u, x = netIn (P.serve w.best u))) : S1 Y w.best h0 n0 r g k :=
  ⟨⟨Nat.le_trans o.1.1 s.le.1, Nat.le_trans s.num.1 o.1.2.1, d.cfg.2.2.2.trans o.1.2.2.1, o.1.2.2.2⟩, fun p q => let ⟨c, e⟩ := o.2 p q; ⟨s.key c ▸ c, e.elim (fun e => .inl (Nat.le_trans e s.le.1)) fun ⟨y, m, t⟩ =>
    (a y m).imp (s.gain y _ t) fun j => ⟨y, j.1, s.aim y _ t j.2⟩⟩⟩
theorem Iw.imp {X X'} (I : Iw E Y κ w X) (s : ∀ j h n, w.hosts[j]? = some h → Bs E Y w h → Un w h → Pot Y κ w h n → X j h n → X' j h n) : Iw E Y κ w X' :=
  ⟨I.files, I.snaps, fun j h a => let ⟨p, q, r⟩ := I.hosts j h a; ⟨p, q, fun e => (r e).imp fun n y => ⟨y.1, s j h n a p q y.1 y.2⟩⟩⟩
theorem Iw.back {X} (I : Iw E Y κ w X) (x : ∀ j h g n, Wk h g → X j h n → X j g n) : Iw E Y κ (pBack E co w k) X := let a := I.answer (k := k) (co := co) (no := false) x; ⟨a.files, fun s m => (a.snaps s m).imp (fun ⟨a, b, c⟩ => ⟨a, b, c⟩) fun y e => (y e).imp fun _ ⟨a, b, c⟩ => ⟨a, b, c⟩,
  fun j h m => (a.hosts j h m).imp (fun ⟨a, b, c⟩ => ⟨a, b, c⟩) (.imp_right fun y e => (y e).imp fun _ => .imp_left fun ⟨a, b, c⟩ => ⟨a, b, c⟩)⟩
theorem Iw.atw {X f} (I : Iw E Y κ w X) (x : ∀ j h g n, Wk h g → X j h n → X j g n) (a : ∀ h, Wk h (f h) := by exact fun _ => ⟨rfl, ⟨rfl, rfl⟩, ⟨Nat.le_refl _, by simp [Host.arms]⟩, id⟩) : Iw E Y κ (w.at i f) X :=
  I.wk ⟨Nat.le_refl _, rfl, rfl, rfl, rfl⟩ (fun _ _ m => let ⟨h, p, e⟩ := at_inv m; ⟨h, p, by rw [e]; split; exact a h; exact .refl⟩) x
theorem Iw.ati {f} (I : Iw E Y κ w (Xi Y b i S)) (a : ∀ h, (f h).sm = h.sm ∧ (f h).fair = h.fair ∧ (h.beat ≤ w.now → (f h).beat ≤ w.now)) (s : ∀ h n, Bs E Y w h → S h n → S' (f h) n) : Iw E Y κ (w.at i f) (Xi Y b i S') :=
  I.map (fun _ => id) (Nat.le_refl _) (Nat.le_refl _) ⟨rfl, rfl⟩ fun j _ m => let ⟨h, p, e⟩ := at_inv m; ⟨h, p, by rw [e]; split; exact (a h).1; rfl, fun u y => by
    rw [e]; split; rotate_left; exact ⟨u.num, y.1, fun _ t x => ⟨t.num, fun e => absurd e.symm ‹_›, x.2⟩⟩
    subst j; exact ⟨⟨(a h).2.1 ▸ u.num.1, (a h).2.2 u.num.2⟩, (a h).2.1 ▸ y.1, fun _ t x => ⟨t.num.le (Nat.le_refl _) (Nat.le_of_eq (a h).2.1) (by rw [show (f h).st = h.st from congrArg (·.1) (a h).1]; exact id), fun _ => s _ _ u (x.1 rfl), (absurd rfl ·)⟩⟩⟩
theorem pBack_same : (pBack E co w k).best = w.best ∧ (pBack E co w k).now = w.now := ⟨answer_eq.1.2.2.1, answer_eq.1.1⟩
variable (f : E.wf = true) (q : U.Uq) (kf : Kf Y κ z)
include f q
theorem pNet_eq (Y : Sync U) (m : Mid U E z v) : (∀ y, pNet E i co v (P.serve v.best y) = feed E i co v (netIn (P.serve v.best y))) ∧ ∀ _ : P.Get, let y := ((P.news v.best).1, [], (P.news v.best).2); pNet E i co v y = feed E i co v (netIn y) := by
  have a (y) := Y.heard y (m.cx f q Y.wt)
  have e {hs} (x : ∀ y ∈ hs, ∃ a c, a :: c ∈ v.chains ∧ N.hdr a = y) : heardOk v hs [] = true := by
    simp only [heardOk, all_nil, Bool.and_true, all_eq_true, any_eq_true]; exact fun y u => let ⟨_, _, p, t⟩ := x y u; ⟨_, p, by simpa using t⟩
  exact ⟨fun y => if_pos ((a y).2 ▸ e fun t u => (a y).1 t (mem_append_left _ u)), fun y => if_pos (e fun t u => (a y).1 t (mem_append_right _ u))⟩
include kf
theorem Iw.feedi {x} (I : Iw E Y κ w (Xi Y b i S)) (m : Mid U E z w) (l : Le (LedgerRules.HushGames.feed E i co w x) z) (s : ∀ h g n k, Fed i co x w (LedgerRules.HushGames.feed E i co w x) h g → Bs E Y w h → Un w h → Pot Y κ w h n → Stp Y w x h g n k → S h n → S' g k)
    (hd : ∀ s hs pf y, x = .net s hs pf y → heardOk w hs pf = true := by exact nofun) : Iw E Y κ (LedgerRules.HushGames.feed E i co w x) (Xi Y b i S') :=
  I.feed f q kf m l hd (fun _ e _ _ x => ⟨(absurd · e), x.2⟩) fun h g n k _ d _ u y p _ t x => ⟨fun _ => s h g n k d u y p t (x.1 rfl), (absurd rfl ·)⟩
theorem Iw.net {y l r} (I : Iw E Y κ v (Xi Y v.best i (S1 Y v.best h0 n0 l))) (m : Mid U E z v) (m' : Mid U E z (pNet E i co v y)) (a : l = r ∧ y = ((P.news v.best).1, [], (P.news v.best).2) ∨ ∃ g, l = g :: r ∧ y = P.serve v.best g) :
    Iw E Y κ (pNet E i co v y) (Xi Y v.best i (S1 Y v.best h0 n0 r)) := by
  have l' := m'.le; have e := pNet_eq (i := i) (co := co) f q Y m; by_cases c : heardOk v y.1 y.2.1 = true
  · rw [pNet, if_pos c] at l' ⊢; refine I.feedi f q kf m l' (fun h g n k d _ _ _ s o => o.fed d s fun t u => ?_) fun _ _ _ _ e => by cases e; exact c
    rcases a with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩; exact .inr ⟨u, .inl rfl⟩; exact (mem_cons.1 u).imp (by rintro rfl; rfl) fun u => ⟨u, .inr ⟨_, rfl⟩⟩
  · rw [pNet, if_neg c]; rcases a with ⟨rfl, -⟩ | ⟨g, rfl, rfl⟩; exact I
    have a := Y.heard g (m.cx f q Y.wt); refine absurd ?_ c; rw [a.2]; simp only [heardOk, all_nil, Bool.and_true, all_eq_true, any_eq_true]; exact fun y u => let ⟨_, _, p, t⟩ := a.1 y (mem_append_left _ u); ⟨_, p, by simpa using t⟩
theorem Iw.rep {x slow} (c : U.word co) (I : Iw E Y κ v (Xi Y v.best i (S1 Y v.best h0 n0 []))) (m : Mid U E z v) (m' : Mid U E z (pRep E i h slow co v x)) : Iw E Y κ (pRep E i h slow co v x) (Xi Y v.best i (S1 Y v.best h0 n0 [])) := by
  have l := m'.le; unfold pRep at l ⊢; split; exact I; split; exact I.atw (Xi.wk S1.wk)
  rw [if_neg ‹_›, if_neg ‹_›] at l; have := (I.back (co := co) (k := x.2) (Xi.wk S1.wk)); rw [← (pBack_same (E := E) (co := co) (k := x.2)).1] at this ⊢
  exact this.feedi f q kf (m.go (go_back c .refl) ((feed_fm ..).le.trans l)) l fun h g n k d _ _ _ s o => o.fed d s nofun
/-- after the user's word a host at the best tip would show -/
theorem Iw.stale {p : Prop} (I : Iw E Y κ v (Xi Y b i S)) (m : Mid U E z v) (m' : Mid U E z (pOld E i co v)) (a : ∀ h n, Bs E Y v h → Un v h → Pot Y κ v h n → S h n → p → Y.Lit h.st v.best ∧ h.kn v.best.length)
    (s : ∀ h g n k, Fed i co .stale v (LedgerRules.HushGames.feed E i co v .stale) h g → Stp Y v .stale h g n k → S h n → S g k) : Iw E Y κ (pOld E i co v) (Xi Y b i fun h n => S h n ∧ (p → Y.Lit h.st v.best ∧ Y.On h.st v.now)) := by
  have l := m'.le; unfold pOld at l ⊢; split
  · rename_i e; refine I.imp fun j h n u t y r x => ⟨fun j => ⟨x.1 j, fun p => ?_⟩, x.2⟩; subst j; obtain ⟨a1, a2⟩ := a h n t y r (x.1 rfl) p
    simp only [u, Option.any_some, Host.fresh, Bool.and_eq_true, Option.any_none, Bool.false_or, Option.any_eq_true, beq_iff_eq] at e; obtain ⟨⟨-, e, -⟩, s, s1, s2⟩ := e
    exact ⟨a1, (Y.lit a1).2 _ ((r.sh s s1).2.1 s2) e (t.cf.2.2 ▸ a2)⟩
  · rw [if_neg ‹_›] at l; exact I.feedi f q kf m l fun h g n k d t y r u x => ⟨s h g n k d u x, fun p => let ⟨a1, a2⟩ := a h n t y r x p; ⟨(u.top a1).1, (u.top a1).2.1 (.inr ⟨rfl, a2⟩)⟩⟩
end LedgerRules.HushGames
