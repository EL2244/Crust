import FaultMachine
/-! Changed words. Fix for each stage a side that is left alone, and one copy each of X and A that is not.
Between honest cells in any order, ALL other slots, the buffers of stages kept on side a, BO and those two
copies may be overwritten, any number of times. This covers one changed word and one faulted cell that
writes a slot or a buffer. Not covered: D, the flag, copies of S (but see rd_two), Load, Noise, Wipe. -/
namespace Fault
open Tm Function
structure Side where
  P : Bool
  I : Bool
  T : ℕ → Bool
  G : Bool
  M : Bool
  J : Bool
  X : Fin 3
  A : Fin 3
variable (ST n : ℕ) (par : ℕ → Bool) (s : Side)
/-- m' differs from m in unprotected words only. -/
structure Spoil (m m' : St) : Prop where
  flag : m'.flag = m.flag
  pressHeld : m'.pressHeld = m.pressHeld
  scrn : m'.scrn = m.scrn
  pr : m'.pr = m.pr
  X : ∀ i ≠ s.X, m'.X i = m.X i
  A : ∀ i ≠ s.A, m'.A i = m.A i
  S : m'.S = m.S
  D : m'.D = m.D
  P : m'.P s.P = m.P s.P
  I : m'.I s.I = m.I s.I
  Ts : ∀ i, m'.Ts i (s.T i) = m.Ts i (s.T i)
  B : ∀ i, s.T i → m'.B i = m.B i
  Gs : m'.Gs s.G = m.Gs s.G
  Ms : m'.Ms s.M = m.Ms s.M
  BM : s.M → m'.BM = m.BM
  Js : m'.Js s.J = m.Js s.J
structure CoreRest (m : St) (x a : ℕ) : Prop where
  X : ∀ i ≠ s.X, m.X i = x
  A : ∀ i ≠ s.A, m.A i = a
  S : ∀ i, m.S i = 0 ∨ m.S i = ST
  D : ∀ u, m.D = some u → u = d x ∧ x % 2 = 1 ∧ m.scrn = x ∧ (m.pressHeld → x ∈ m.pr)
  P : ∀ u, m.P s.P = some u → u = d x ∧ x % 2 = 1 ∧ x ∈ m.pr
  I : ∀ u, m.I s.I = some u → u = bid
  Ts : ∀ i, tv m x a (m.Ts i (s.T i)) (tT (tape ST x a bid) (i + 1))
  B : ∀ i, s.T i → tv m x a (m.B i) (nd i (tape ST x a bid))
  Gs : tv m x a (live (m.Gs s.G)) (tG n (tape ST x a bid))
  Ms : tv m x a (live (m.Ms s.M)) (tM n (tape ST x a bid))
  BM : s.M → tv m x a (live m.BM) (ms (tape ST x a bid) (tG n (tape ST x a bid)))
  Js : tv m x a (live (m.Js s.J)) (J (tM n (tape ST x a bid)))
inductive Reach (m0 : St) : St → Prop
  | start : Reach m0 m0
  | cell {m} (c) : Reach m0 m → Reach m0 (step ST n par m c)
  | spoil {m m'} : Reach m0 m → Spoil s m m' → Reach m0 m'

/-- Two equal copies outvote the third. -/
theorem rd_two {c : Fin 3 → ℕ} {j x} (h : ∀ i ≠ j, c i = x) : rd c = rd fun _ => x := by
  have : maj c = maj fun _ => x := by
    unfold maj
    apply Nat.eq_of_testBit_eq; intro k
    fin_cases j
    · simp [h 1 (by decide), h 2 (by decide)]
    · simp [h 0 (by decide), h 2 (by decide)]; cases x.testBit k <;> simp
    · simp [h 0 (by decide), h 1 (by decide)]; tauto
  simp only [rd, this]
lemma sel_side {t u} (b) (h : sel t = some u) : t b = some u ∧ live (t b) = some u := by
  have k := sel_some h
  unfold sel at h; split_ifs at h with c
  cases b
  · exact k
  · exact c.1 ▸ k
variable {ST n par s} {m : St} {x a : ℕ} (h : CoreRest ST n s m x a)
include h
lemma CoreRest.ok {y} (e : ok par m = some y) : y = x ∧ x % 2 = 1 ∧ x ∈ m.pr := by
  simp only [Fault.ok, rd_two h.X, Option.bind_eq_some_iff, rd_const] at e
  obtain ⟨_, ⟨rfl, t⟩, e⟩ := e
  split_ifs at e with c
  exact ⟨(Option.some.inj e).symm, t, (h.P _ (sel_side _ c.1).1).2.2⟩
/-- Secret lanes always run on the true tape of a pressed request. -/
lemma CoreRest.tp {t} (e : tp par m = some t) : t = tape ST x a bid ∧ x % 2 = 1 ∧ a % 2 = 1 ∧ x ∈ m.pr := by
  simp only [Fault.tp, rd_two h.A, Option.bind_eq_bind, Option.bind_eq_some_iff, rd_const, Option.pure_def, Option.some.injEq] at e
  obtain ⟨y, e1, s, e2, _, ⟨rfl, ta⟩, i, e3, rfl⟩ := e
  obtain ⟨rfl, tx, p⟩ := h.ok e1
  have : s = ST := by
    unfold rd maj at e2
    rcases h.S 0 with a | a <;> rcases h.S 1 with b | b <;> rcases h.S 2 with c | c <;> simp [a, b, c] at e2 <;> exact e2.2.symm
  exact ⟨by rw [this, h.I _ (sel_side _ e3).1], tx, ta, p⟩
lemma CoreRest.prev : ∀ i {p}, prev m i = some p → p = tT (tape ST x a bid) i
  | 0, _, e => (Option.some.inj e).symm
  | i + 1, _, e => (h.Ts i _ (sel_side _ e).1).1
lemma CoreRest.move {x' a' X A} (nt : ¬ (x % 2 = 1 ∧ a % 2 = 1)) (hx : x % 2 = 1 → x' = x) (hX : ∀ i ≠ s.X, X i = x')
    (hA : ∀ i ≠ s.A, A i = a') : CoreRest ST n s { m with X := X, A := A } x' a' :=
  have k : ∀ {v t t'}, tv m x a v t → tv { m with X := X, A := A } x' a' v t' :=
    fun q u e => (nt ⟨(q u e).2.1, (q u e).2.2.1⟩).elim
  ⟨hX, hA, h.S, fun u e => hx (h.D u e).2.1 ▸ h.D u e, fun u e => hx (h.P u e).2.1 ▸ h.P u e, h.I, fun i => k (h.Ts i),
    fun i b => k (h.B i b), k h.Gs, k h.Ms, fun b => k (h.BM b), k h.Js⟩
lemma CoreRest.act (c : Cell) : ∃ x a, CoreRest ST n s (act ST n par m c) x a := by
  cases c <;> simp only [Fault.act]
  case load y =>
    split_ifs with c
    · rw [rd_two h.X, rd_none] at c
      exact ⟨y, a, h.move (fun z => c z.1) (fun z => (c z).elim) (fun _ _ => rfl) h.A⟩
    · exact ⟨x, a, h⟩
  case noise y =>
    split_ifs with c
    · rw [rd_two h.A, rd_none] at c
      exact ⟨x, y, h.move (fun z => c.2 z.2) (fun _ => rfl) h.X fun _ _ => rfl⟩
    · exact ⟨x, a, h⟩
  case draw =>
    refine ⟨x, a, ?_⟩
    split
    · exact { h with D := by simp }
    · next y e =>
      rw [rd_two h.X, rd_const] at e
      exact { h with D := by simp [e] }
  case F i =>
    refine ⟨x, a, ?_⟩
    split_ifs
    · exact { h with S := fun j => by by_cases e : j = i <;> simp [e, h.S] }
    · exact h
  case P b =>
    refine ⟨x, a, { h with P := fun u e => ?_ }⟩
    by_cases k : s.P = b
    · simp only [k, update_self, rd_two h.X, Option.bind_eq_some_iff, rd_const] at e
      obtain ⟨_, ⟨rfl, t⟩, e⟩ := e
      split_ifs at e with c
      exact ⟨(Option.some.inj e).symm, t, (h.D _ c.2).2.2.2 c.1⟩
    · exact h.P u (by simpa only [update_of_ne k] using e)
  case I b =>
    refine ⟨x, a, { h with I := fun u e => ?_ }⟩
    by_cases k : s.I = b
    · simp [k] at e; exact e.2.symm
    · exact h.I u (by simpa only [update_of_ne k] using e)
  case TA i =>
    refine ⟨x, a, { h with Ts := fun j u q => ?_ }⟩
    by_cases e : j = i
    · subst e
      by_cases k : s.T j = false
      · simp only [k, update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
        obtain ⟨t, e1, p, e2, rfl⟩ := q
        exact ⟨by rw [(h.tp e1).1, h.prev _ e2, tT], (h.tp e1).2⟩
      · exact h.Ts j u (by simpa only [update_self, update_of_ne k] using q)
    · exact h.Ts j u (by simpa only [update_of_ne e] using q)
  case TB i =>
    refine ⟨x, a, { h with B := fun j b u q => ?_ }⟩
    by_cases e : j = i
    · subst e
      simp only [update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
      obtain ⟨t, e1, p, e2, rfl⟩ := q
      exact ⟨by rw [(h.tp e1).1], (h.tp e1).2⟩
    · exact h.B j b u (by simpa only [update_of_ne e] using q)
  case K i =>
    refine ⟨x, a, { h with Ts := fun j u q => ?_ }⟩
    by_cases e : j = i
    · subst e
      by_cases k : s.T j = true
      · simp only [k, update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
        obtain ⟨_, _, p, e2, b, e3, _, _, rfl⟩ := q
        have := h.B j k _ (live_if e3).1
        exact ⟨by rw [h.prev _ e2, this.1, tT], this.2⟩
      · exact h.Ts j u (by simpa only [update_self, update_of_ne k] using q)
    · exact h.Ts j u (by simpa only [update_of_ne e] using q)
  case G b e =>
    refine ⟨x, a, { h with Gs := fun u q => ?_ }⟩
    by_cases k : s.G = b
    · obtain ⟨q, ne⟩ := live_if q
      simp only [k, update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
      obtain ⟨t, e1, p, e2, rfl⟩ := q
      cases e
      · exact ⟨by rw [h.prev _ e2]; rfl, (h.Ts n _ (sel_side _ e2).1).2⟩
      · exact (ne rfl).elim
    · exact h.Gs u (by simpa only [update_of_ne k] using q)
  case J b e =>
    refine ⟨x, a, { h with Js := fun u q => ?_ }⟩
    by_cases k : s.J = b
    · obtain ⟨q, ne⟩ := live_if q
      simp only [k, update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
      obtain ⟨t, e1, p, e2, rfl⟩ := q
      cases e
      · exact ⟨by rw [(h.Ms _ (sel_side _ e2).2).1]; rfl, (h.Ms _ (sel_side _ e2).2).2⟩
      · exact (ne rfl).elim
    · exact h.Js u (by simpa only [update_of_ne k] using q)
  case MA e =>
    refine ⟨x, a, { h with Ms := fun u q => ?_ }⟩
    by_cases k : s.M = false
    · obtain ⟨q, ne⟩ := live_if q
      simp only [k, update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
      obtain ⟨t, e1, p, e2, rfl⟩ := q
      cases e
      · exact ⟨by rw [(h.tp e1).1, (h.Gs _ (sel_side _ e2).2).1]; rfl, (h.tp e1).2⟩
      · exact (ne rfl).elim
    · exact h.Ms u (by simpa only [update_of_ne k] using q)
  case MB e =>
    refine ⟨x, a, { h with BM := fun _ u q => ?_ }⟩
    obtain ⟨q, ne⟩ := live_if q
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
    obtain ⟨t, e1, p, e2, rfl⟩ := q
    cases e
    · exact ⟨by rw [(h.tp e1).1, (h.Gs _ (sel_side _ e2).2).1]; rfl, (h.tp e1).2⟩
    · exact (ne rfl).elim
  case KM =>
    refine ⟨x, a, { h with Ms := fun u q => ?_ }⟩
    by_cases k : s.M = true
    · obtain ⟨q, ne⟩ := live_if q
      simp only [k, update_self, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at q
      obtain ⟨_, _, g, e2, b, e3, _, _, rfl⟩ := q
      exact ⟨by rw [(h.Gs _ (sel_side _ e2).2).1, (h.BM k _ e3).1]; rfl, (h.BM k _ e3).2⟩
    · exact h.Ms u (by simpa only [update_of_ne k] using q)
  all_goals exact ⟨x, a, { h with }⟩
omit h

theorem reach_inv {m0 : St} (h0 : m0.flag = false) (r : Reach ST n par s m0 m) : m.flag → ∃ x a, CoreRest ST n s m x a := by
  induction r with
  | start => intro f; simp [h0] at f
  | @spoil m m' _ sp h =>
    intro f
    obtain ⟨x, a, k⟩ := h (sp.flag ▸ f)
    have t : ∀ {v t}, tv m x a v t → tv m' x a v t := fun q u e => by rw [sp.pr]; exact q u e
    exact ⟨x, a, fun i e => (sp.X i e).trans (k.X i e), fun i e => (sp.A i e).trans (k.A i e), sp.S ▸ k.S,
      by rw [sp.D, sp.scrn, sp.pressHeld, sp.pr]; exact k.D, by rw [sp.P, sp.pr]; exact k.P, sp.I ▸ k.I,
      fun i => sp.Ts i ▸ t (k.Ts i), fun i b => sp.B i b ▸ t (k.B i b), sp.Gs ▸ t k.Gs, sp.Ms ▸ t k.Ms,
      fun b => sp.BM b ▸ t (k.BM b), sp.Js ▸ t k.Js⟩
  | @cell m c _ h =>
    have w : CoreRest ST n s (wipe m) 0 0 := by constructor <;> simp [wipe, tv, live]
    have gen : (if m.flag then act ST n par m c else m).flag → ∃ x a, CoreRest ST n s (if m.flag then act ST n par m c else m) x a := by
      split_ifs with f
      · obtain ⟨x, a, k⟩ := h f; exact fun _ => k.act c
      · exact h
    cases c
    case w1 => exact fun _ => ⟨0, 0, w⟩
    case w2 => exact fun _ => ⟨0, 0, { w with }⟩
    case w7 => exact fun f => let ⟨x, a, k⟩ := h f; ⟨x, a, { k with S := fun _ => .inl rfl }⟩
    case tS i => exact fun f => let ⟨x, a, k⟩ := h f; ⟨x, a, { k with S := fun j => by by_cases e : j = i <;> simp [step, e, k.S] }⟩
    case reset => exact fun f => absurd f (by simp [step])
    case press =>
      intro f
      obtain ⟨x, a, k⟩ := h f
      have t : ∀ {v t}, tv m x a v t → tv (step ST n par m .press) x a v t :=
        fun q u e => ⟨(q u e).1, (q u e).2.1, (q u e).2.2.1, .inr (q u e).2.2.2⟩
      exact ⟨x, a, k.X, k.A, k.S, fun u e => ⟨(k.D u e).1, (k.D u e).2.1, (k.D u e).2.2.1, fun _ => .inl (k.D u e).2.2.1.symm⟩,
        fun u e => ⟨(k.P u e).1, (k.P u e).2.1, .inr (k.P u e).2.2⟩, k.I, fun i => t (k.Ts i), fun i b => t (k.B i b),
        t k.Gs, t k.Ms, fun b => t (k.BM b), t k.Js⟩
    all_goals exact gen

/-- Out still sends only the true signature of a pressed request. -/
theorem spoiled {m0 : St} (h0 : m0.flag = false) (r : Reach ST n par s m0 m) (x bm bo) (o : Sends n par m x bm bo) :
    x ∈ m.pr ∧ ∃ a, bm = ms (tape ST x a bid) (tG n (tape ST x a bid)) ∧ bo = tO n (tape ST x a bid) ∧
      prev m (n + 1) = some (tT (tape ST x a bid) (n + 1)) ∧ sel m.Gs = some (tG n (tape ST x a bid)) ∧
      sel m.Js = some (J (tM n (tape ST x a bid))) := by
  obtain ⟨f, o, _, b, ⟨g, eg, e⟩, j, t, p, e1, e2, e3⟩ := o
  obtain ⟨y, a, k⟩ := reach_inv h0 r f
  obtain ⟨rfl, _, q⟩ := k.ok o
  have r := k.prev _ e2
  refine ⟨q, a, (Tm.M.inj (k.Ms _ (sel_side _ e).2).1).2, ?_, r ▸ e2, (k.Gs _ (sel_side _ eg).2).1 ▸ eg,
    (k.Js _ (sel_side _ e1).2).1 ▸ e1⟩
  rw [Option.some.inj (b.symm.trans e3), r, (k.Js _ (sel_side _ e1).2).1, (Tm.nd.inj (Tm.T.inj r).2).2]; rfl
end Fault
#print axioms Fault.spoiled
