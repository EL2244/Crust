import TwoWayAutomata.BoolMatrix

/-!
# The standard constructions on automata

Guessing a path, and a one-way automaton regarded as a two-way one.
-/

namespace TwoWayAutomata

open BoolMatrix

variable {α K K' H : Type} {w : List α} {i : ℕ}

/-! ## The tape -/

@[simp] theorem tape_zero : tape w 0 = .leftEnd := rfl

theorem tape_of_lt (h : i < w.length) : tape w (i + 1) = .letter w[i] := dite_eq_left h

theorem tape_of_ge (h : w.length ≤ i) : tape w (i + 1) = .rightEnd := dite_eq_right (Nat.not_lt.2 h)

theorem tape_eq_leftEnd : tape w i = .leftEnd ↔ i = 0 := by unfold tape; grind

theorem tape_eq_rightEnd : tape w i = .rightEnd ↔ w.length < i := by unfold tape; grind

/-- A head that does not move right from `⊣` stays on the tape. -/
theorem apply_le {d : Move} (hi : i ≤ w.length + 1) (h : tape w i = .rightEnd → d ≠ .right) :
    d.apply i ≤ w.length + 1 := by
  rw [tape_eq_rightEnd] at h
  cases d <;> grind [Move.apply]

/-! ## Two-way deterministic automata -/

/-- Rename the states by `f`, and do `yes` in place of accepting and `no` in place of rejecting. -/
def Transition.subst (a : Transition K) (f : K → K') (yes no : Transition K') : Transition K' :=
  match a with
  | go r d => go (f r) d
  | accept => yes
  | reject => no

theorem Transition.subst_ne_go {f : K → K'} {yes no : Transition K'} {a : Transition K} {d : Move} {r' : K'}
    (ha : ∀ r, a ≠ go r d) (hyes : yes ≠ go r' d) (hno : no ≠ go r' d) : a.subst f yes no ≠ go r' d := by
  cases a with
  | go r d' => exact fun h => ha r (by cases h; rfl)
  | accept => exact hyes
  | reject => exact hno

namespace TwoDFA

variable {M : TwoDFA α K} {p : K}

theorem mem_accepts : w ∈ M.accepts ↔ M.AcceptsFrom w M.start 0 := .rfl

/-- Determinism: a configuration leads to acceptance if and only if its successor does. -/
theorem acceptsFrom_iff : M.AcceptsFrom w p i ↔
    match M.δ p (tape w i) with
    | .go r d => M.AcceptsFrom w r (d.apply i)
    | .accept => True
    | .reject => False := by
  constructor
  · rintro (h | ⟨h, next⟩) <;> rw [h] <;> trivial
  · split
    exacts [.go ‹_›, fun _ => .accept ‹_›, False.elim]

/-- The states can be numbered. -/
theorem exists_numbered [Fintype K] (M : TwoDFA α K) {s : ℕ} (hs : Fintype.card K = s) :
    ∃ M' : TwoDFA α (Fin s), M'.accepts = M.accepts := by
  let e := Fintype.equivFinOfCardEq hs
  let M' : TwoDFA α (Fin s) :=
    { start := e M.start
      δ := fun p σ => (M.δ (e.symm p) σ).subst e .accept .reject
      not_left := fun _ _ => Transition.subst_ne_go (M.not_left _) nofun nofun
      not_right := fun _ _ => Transition.subst_ne_go (M.not_right _) nofun nofun }
  have forth {w p i} (h : M.AcceptsFrom w p i) : M'.AcceptsFrom w (e p) i := by
    induction h with
    | accept h => exact .accept (by simp only [M', e.symm_apply_apply, h]; rfl)
    | go h _ ih => exact .go (by simp only [M', e.symm_apply_apply, h]; rfl) ih
  have back {w p i} (h : M'.AcceptsFrom w p i) : M.AcceptsFrom w (e.symm p) i := by
    induction h with
    | @accept p i h | @go p i _ _ h _ ih =>
      rw [acceptsFrom_iff]
      cases step : M.δ (e.symm p) (tape w i) <;> simp only [M', step] at h <;> cases h <;> simp_all
  exact ⟨M', Language.ext fun w => ⟨fun h => by simpa [M', mem_accepts] using back h, forth⟩⟩

open Classical in
/-- A one-way automaton as a two-way automaton with the same states, which only moves to the right. -/
noncomputable def ofDFA (D : DFA α K) : TwoDFA α K where
  start := D.start
  δ
    | p, .leftEnd => .go p .right
    | p, .letter a => .go (D.step p a) .right
    | p, .rightEnd => if p ∈ D.accept then .accept else .reject
  not_left := nofun
  not_right _ _ := by dsimp only; split <;> nofun

theorem accepts_ofDFA (D : DFA α K) : (ofDFA D).accepts = D.accepts := by
  ext w
  have rest (i : ℕ) (hi : i ≤ w.length) : ∀ p, (ofDFA D).AcceptsFrom w p (i + 1) ↔ w.drop i ∈ D.acceptsFrom p := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro p
      rw [acceptsFrom_iff, tape_of_ge le_rfl]
      by_cases h : p ∈ D.accept <;> simp [ofDFA, DFA.mem_acceptsFrom, h]
    | of_succ i hi ih =>
      intro p
      rw [acceptsFrom_iff, tape_of_lt hi, List.drop_eq_getElem_cons hi]
      exact ih _
  exact acceptsFrom_iff.trans (rest 0 (Nat.zero_le _) D.start)

end TwoDFA

/-! ## Two-way nondeterministic automata -/

namespace TwoNFA

theorem acceptsFrom_iff {N : TwoNFA α K} {p : K} : N.AcceptsFrom w p i ↔
    .accept ∈ N.δ p (tape w i) ∨ ∃ r d, .go r d ∈ N.δ p (tape w i) ∧ N.AcceptsFrom w r (d.apply i) :=
  ⟨fun | .accept h => .inl h | .go h next => .inr ⟨_, _, h, next⟩,
    fun | .inl h => .accept h | .inr ⟨_, _, h, next⟩ => .go h next⟩

/-- A one-way automaton as a two-way automaton with the same states. It guesses its initial state on `⊢`. -/
def ofNFA (N : NFA α K) (p₀ : K) : TwoNFA α K where
  start := p₀
  δ
    | _, .leftEnd => (.go · .right) '' N.start
    | p, .letter a => (.go · .right) '' N.step p a
    | p, .rightEnd => {x | x = .accept ∧ p ∈ N.accept}
  not_left := by simp
  not_right := by simp

theorem accepts_ofNFA (N : NFA α K) (p₀ : K) : (ofNFA N p₀).accepts = N.accepts := by
  ext w
  have moves {p i} {C : Set K} (h : (ofNFA N p₀).δ p (tape w i) = (.go · .right) '' C) :
      (ofNFA N p₀).AcceptsFrom w p i ↔ ∃ r ∈ C, (ofNFA N p₀).AcceptsFrom w r (i + 1) := by
    rw [acceptsFrom_iff, h]
    refine ⟨?_, fun ⟨r, hr, next⟩ => .inr ⟨r, .right, ⟨r, hr, rfl⟩, next⟩⟩
    rintro (⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨_, hr, ⟨⟩⟩, next⟩)
    exact ⟨_, hr, next⟩
  have rest (i : ℕ) (hi : i ≤ w.length) :
      ∀ C, (∃ p ∈ C, (ofNFA N p₀).AcceptsFrom w p (i + 1)) ↔ w.drop i ∈ N.acceptsFrom C := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro C
      rw [List.drop_length, NFA.nil_mem_acceptsFrom]
      congr! 3 with p
      rw [acceptsFrom_iff, tape_of_ge le_rfl]
      simp [ofNFA]
    | of_succ i hi ih =>
      intro C
      have step (p : K) := moves (p := p) (i := i + 1) (C := N.step p w[i]) (by rw [tape_of_lt hi]; rfl)
      rw [List.drop_eq_getElem_cons hi, NFA.cons_mem_acceptsFrom, ← ih]
      simp only [step, NFA.mem_stepSet]
      exact ⟨fun ⟨p, hp, r, hr, h⟩ => ⟨r, ⟨p, hp, hr⟩, h⟩, fun ⟨r, ⟨p, hp, hr⟩, h⟩ => ⟨p, hp, r, hr, h⟩⟩
  exact (moves (C := N.start) rfl).trans (rest 0 (Nat.zero_le _) _)

end TwoNFA

/-! ## Runs and paths -/

/-- The runs of a one-way automaton are the paths of a layered graph whose lanes are the states. -/
theorem mem_accepts_iff_prod (N : NFA α K) : w ∈ N.accepts ↔
    ∃ p r, p ∈ N.start ∧ (p, r) ∈ (w.map fun a => {e : K × K | e.2 ∈ N.step e.1 a}).prod ∧ r ∈ N.accept := by
  rw [N.accepts_eq_acceptsFrom_start]
  generalize N.start = C
  induction w generalizing C with
  | nil => simp
  | cons a w ih =>
    simp only [NFA.cons_mem_acceptsFrom, ih, NFA.mem_stepSet, List.map_cons, List.prod_cons, mem_mul, Set.mem_ofPred_eq]
    exact ⟨fun ⟨q, r, ⟨p, hp, hq⟩, path, hr⟩ => ⟨p, r, hp, ⟨q, hq, path⟩, hr⟩,
      fun ⟨p, r, hp, ⟨q, hq, path⟩, hr⟩ => ⟨q, r, ⟨p, hp, hq⟩, path, hr⟩⟩

/-- The guessing automaton accepts the words whose product is not zero. -/
theorem mem_accepts_guessPath (layer : α → BoolMatrix H) : w ∈ (guessPath layer).accepts ↔ (w.map layer).prod ≠ ∅ := by
  simp [mem_accepts_iff_prod, ne_empty_iff, guessPath]

end TwoWayAutomata
