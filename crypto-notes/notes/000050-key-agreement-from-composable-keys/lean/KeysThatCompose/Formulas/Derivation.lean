import KeysThatCompose.Formulas.Rounds

/-!
# The rounds of all steps, one after the other

Steps that take no round are done by Bob alone, all at once, just before the next round or the final test.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations Formula

variable {G X : Type}

/-! ## The timetable -/

section
variable (start : Formula G) (lines : List (ℕ × Formula G))

/-- Each step, as its old line, its number of rounds and its new line. -/
def steps : List (Formula G × ℕ × Formula G) := (start :: lines.map fun line => line.2).zip lines

/-- The step in which round `j` falls, and how many rounds of that step have gone before. After the last round, the
last line is repeated. -/
def stage (j : ℕ) : (Formula G × ℕ × Formula G) × ℕ :=
  let last := (lines.map fun line => line.2).getLastD start
  ((steps start lines).flatMap fun step => (List.range step.2.1).map fun k => (step, k)).getD j ((last, 0, last), 0)

/-- The steps that begin when `j` rounds have gone by. -/
def beginning (j : ℕ) : List (Formula G × ℕ × Formula G) :=
  (List.range lines.length).filterMap fun i => if rounds (lines.take i) = j then (steps start lines)[i]? else none

variable (r : ℕ) (B : Formula G) (j : ℕ)

theorem rounds_cons : rounds ((r, B) :: lines) = r + rounds lines := rfl

theorem steps_cons : steps start ((r, B) :: lines) = (start, r, B) :: steps B lines := rfl

theorem stage_cons : stage start ((r, B) :: lines) j = if j < r then ((start, r, B), j) else stage B lines (j - r) := by
  simp only [stage, steps_cons, List.map_cons, List.flatMap_cons, List.getLastD_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append, List.length_map, List.length_range]
  split_ifs with early
  exacts [by simp [early], rfl]

theorem beginning_cons : beginning start ((r, B) :: lines) j =
    (if j = 0 then [(start, r, B)] else []) ++ if j < r then [] else beginning B lines (j - r) := by
  rw [beginning, List.length_cons, List.range_succ_eq_map, ← List.singleton_append (x := 0), List.filterMap_append,
    List.filterMap_map]
  congr 1
  · cases j <;> rfl
  have shift (k : ℕ) : r + k = j ↔ ¬j < r ∧ k = j - r := by omega
  split_ifs with early <;> simp [beginning, Function.comp_def, rounds_cons, steps_cons, shift, early, -not_lt]

end

/-! ## The derivation -/

variable [Group G] [DecidableEq G] [Finite G] [MulAction G X] (places : Finset Position) (known : Finset (Literal G))
  (H : ℕ → Subgroup G) (x : X) (test : X → Bool)

/-- What Bob holds at a given stage. -/
def lineAt (s : (Formula G × ℕ × Formula G) × ℕ) : Line (Share places) (Keys known G) :=
  during places known H x s.1.2.1 s.1.1 s.1.2.2 s.2

/-- The round that is played next. -/
def roundAt (s : (Formula G × ℕ × Formula G) × ℕ) :
    Round (Share places) (Share places) F2 (Keys known G) (Points known X) (Option known) :=
  if s.2 = 0 then firstRound places known H x s.1.2.1 s.1.1 s.1.2.2
  else laterRound places known H x s.1.2.1 s.1.1 s.1.2.2 (s.2 - 1)

/-- Bob begins the given steps, one after the other. -/
def beginSteps (l : List (Formula G × ℕ × Formula G)) (held : Holding (Share places) (Points known X)) :
    Holding (Share places) (Points known X) :=
  l.foldl (fun held step => beginStep places known H x step.2.1 step.1 step.2.2 held) held

/-- The derivation as the parties run it. At the end, the `test` is applied to the first point of the only literal. -/
def derivation (start : Formula G) (lines : List (ℕ × Formula G)) :
    Derivation (Share places) (Share places) F2 (Keys known G) (Points known X) (Option known) where
  line j := if j = 0 then start.line places H
    else lineAt places known H x ((stage start lines (j - 1)).1, (stage start lines (j - 1)).2 + 1)
  prepare j held := beginSteps places known H x (beginning start lines j) held
  premise j := lineAt places known H x (stage start lines j)
  round j := roundAt places known H x (stage start lines j)
  read held :=
    if test (beginSteps places known H x (beginning start lines (rounds lines)) held (among places []) 0 none 0) then 1
    else 0

variable {places known H} {A Z : Formula G} {lines : List (ℕ × Formula G)} {j : ℕ}

omit [DecidableEq G] [Finite G] in
theorem Derives.stage_last (h : Derives H A lines Z) : stage A lines (rounds lines) = ((Z, 0, Z), 0) := by
  induction lines generalizing A with
  | nil => exact (show A = Z from h) ▸ rfl
  | cons step lines ih =>
    obtain ⟨r, B⟩ := step
    rw [stage_cons, rounds_cons, ite_eq_right (by omega), Nat.add_sub_cancel_left, ih h.2]

omit [DecidableEq G] [Finite G] in
/-- Each round falls in a step. -/
theorem Derives.exists_step (h : Derives H A lines Z) (covers : ∀ B ∈ A :: lines.map (·.2), Covers places known B)
    (hj : j < rounds lines) : ∃ B r C k, stage A lines j = ((B, r, C), k) ∧ k < r ∧ Step H r B C ∧
      Covers places known B ∧ Covers places known C := by
  induction lines generalizing A j with
  | nil => cases hj
  | cons step lines ih =>
    obtain ⟨r, B⟩ := step
    obtain ⟨old, rest⟩ := List.forall_mem_cons.1 covers
    rw [rounds_cons] at hj
    rw [stage_cons]
    split_ifs with early
    exacts [⟨A, r, B, j, rfl, early, h.1, old, rest B List.mem_cons_self⟩, ih h.2 rest (by omega)]

/-- Between two rounds, Bob gets from the result of the one to the premise of the other by himself. -/
theorem Derives.yields (h : Derives H A lines Z) (covers : ∀ B ∈ A :: lines.map (·.2), Covers places known B)
    (hj : j ≤ rounds lines) : let D := derivation places known H x test A lines
    (D.line j).Yields (D.premise j) (point x) (D.prepare j) := by
  induction lines generalizing A j with
  | nil => exact Nat.le_zero.1 hj ▸ ⟨fun _ => isMask_meaning H _, id⟩
  | cons step lines ih =>
    obtain ⟨r, B⟩ := step
    obtain ⟨old, rest⟩ := List.forall_mem_cons.1 covers
    have new := rest B List.mem_cons_self
    have first := h.1.yields_during x new old
    have later := ih (j := j - r) h.2 rest (by rw [rounds_cons] at hj; omega)
    simp only [derivation, stage_cons, beginning_cons] at later ⊢
    obtain _ | j := j
    · obtain _ | r := r
      exacts [⟨later.masks, fun held => later.held (first.held held)⟩, first]
    rcases Nat.lt_trichotomy (j + 1) r with inside | rfl | beyond
    · simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, inside, Nat.lt_of_succ_lt inside, ↓reduceIte, lineAt,
        h.1.during_succ x new]
      exact ⟨h.1.isMask_between x new j, id⟩
    · simpa [lineAt, during] using later
    · simpa [show ¬j + 1 < r by omega, show ¬j < r by omega, show j + 1 - r = j - r + 1 by omega] using later

theorem Derives.valid (h : Derives H A lines Z) (covers : ∀ B ∈ A :: lines.map (·.2), Covers places known B) :
    (derivation places known H x test A lines).Valid (point x) (rounds lines) where
  masks j hj v := by
    obtain _ | j := j
    · exact isMask_meaning H _
    obtain ⟨B, r, C, k, eq, -, step, -, new⟩ := h.exists_step (j := j) covers hj
    simpa [derivation, lineAt, eq, step.during_succ x new] using step.isMask_between x new k v
  prepare _ hj := h.yields x test covers hj.le
  round j hj := by
    obtain ⟨B, r, C, k, eq, early, step, old, new⟩ := h.exists_step covers hj
    simp only [derivation, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, lineAt, eq, step.during_succ x new]
    obtain _ | k := k
    · rw [during, ite_eq_right early.not_ge]
      exact step.valid_firstRound x new old
    · rw [step.during_succ x new]
      exact step.valid_laterRound x new k

variable {x test}

theorem Derives.reveals {goal : Literal G} (h : Derives H A lines (lit goal))
    (covers : ∀ B ∈ A :: lines.map (·.2), Covers places known B) (refutes : Refutes H test x goal) :
    (derivation places known H x test A lines).Reveals (point x) (rounds lines) := by
  have first := covers A List.mem_cons_self
  obtain ⟨c, one, shares⟩ := A.exists_shares_one
  refine ⟨⟨_, one ▸ first.mem_scheme shares⟩, fun held s holds => ?_⟩
  replace holds := (h.yields x test covers le_rfl).held holds
  simp only [derivation, h.stage_last] at holds ⊢
  generalize beginSteps places known H x _ held = held at holds ⊢
  obtain ⟨c, ⟨secret : c _ = s, -⟩, holds⟩ := holds
  have root : (meaning (S := known) H ((lit goal).labelOf (among places []))).HeldBy (point x)
      (held (among places [])) (c (among places [])) := holds _
  rw [show (lit goal).labelOf (among places []) = goal by rw [among_of_mem first.root]; rfl, secret] at root
  obtain ⟨g, mem, eq : held _ 0 none 0 = _⟩ := heldBy_onBlocks root 0
  obtain ⟨zero, one⟩ := refutes g (mem_support_uniformIn.1 mem)
  rw [eq]
  rcases F2.eq_zero_or_one s with rfl | rfl
  exacts [ite_eq_right (Bool.ne_true_of_eq_false zero), ite_eq_left one]

end KeysThatCompose.Logic
