import RangeAvoidance.Halving.Sequences

/-!
# The binary search (Procedure 8.16 and Claim 8.17)

We keep a sequence that is not hereditarily compressible, at first the word of `2 ^ (N + 1)` different blocks. We go through
its words, and get a *verdict* on each half: its root label if it is hereditarily compressible, and nothing otherwise. If a
half fails, we continue with the sequence that repeats it. Otherwise we have the root labels of both halves, and if this
pair has no preimage we output it. (For a word of one block, the block takes the place of the pair.) If all words
compress, the fault lies further down the chain, and we continue with the derived sequence. Both moves halve the length.

Every decision here is a fact about `G`, so this file defines one missing string, with no mention of an oracle.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

namespace Layout

variable {N : ℕ} (L : Layout N)

/-- The word whose blocks spell out their own paths. -/
def initial : Sequence L := fun _ _ path => ofList L.B path

/-- Where the search stands. The first five fields describe a sequence (Definition 8.10): the initial or a derived
sequence if `path` is empty, and otherwise the part below `path` of one of its words. -/
structure State where
  height : ℕ
  /-- The root labels from which the sequence is derived. -/
  source : L.Roots
  /-- The number of the word that has been halved. -/
  word : ℕ
  /-- The root label of the word before it. -/
  before : Str N
  path : List F2
  /-- The number of words that have been compressed. -/
  done : ℕ
  /-- Their root labels. -/
  roots : L.Roots

/-- The beginning of the search in a whole sequence. -/
def State.whole (height : ℕ) (source : L.Roots) : L.State := ⟨height, source, 0, fun _ => 0, [], 0, source⟩

namespace State

variable {L} (G : Str N → Str L.B) (s : L.State)

/-- The sequence that the state describes. Only the initial sequence has the height `N + 1`. -/
def sequence : L.Sequence := fun l τ path =>
  (if s.height + s.path.length ≤ N then L.derived G (s.height + s.path.length) s.source else L.initial)
    (if s.path = [] then l else s.word) (if s.path = [] then τ else s.before) (s.path ++ path)

/-- The first word that has not been compressed. -/
def current : Word L.B := s.sequence G s.done (L.previous s.roots s.done)

/-- Continue with a half of the current word. -/
def half (b : F2) : L.State :=
  ⟨s.height - 1, s.source, if s.path = [] then s.done else s.word,
    if s.path = [] then L.previous s.roots s.done else s.before, s.path ++ [b], 0, s.roots⟩

/-- The current word has the root label `τ`. Continue with the next word or, after the last, with the derived sequence. -/
def advance (τ : Str N) : L.State :=
  if s.done + 1 < L.J then ⟨s.height, s.source, s.word, s.before, s.path, s.done + 1, L.store s.roots s.done τ⟩
  else whole L (s.height - 1) (L.store s.roots s.done τ)

/-- The verdicts on the two halves of the current word. -/
def verdicts (b : F2) : Option (Str N) := L.verdict G (s.height - 1) ((s.current G).half b)

/-- The target of the root of the current word. -/
def top : Str L.B := if s.height = 0 then s.current G [] else join L.B fun b => (s.verdicts G b).getD fun _ => 0

/-- One step of the search leads to a new state, or to the output. -/
def step : L.State ⊕ Str L.B :=
  if s.height ≠ 0 ∧ s.verdicts G 0 = none then .inl (s.half 0)
  else if s.height ≠ 0 ∧ s.verdicts G 1 = none then .inl (s.half 1)
  else (first (G · = s.top G)).elim (.inr (s.top G)) fun τ => .inl (s.advance τ)

/-- A bound on the number of steps that remain. -/
def remaining : ℕ := s.height * L.J + (L.J - s.done)

/-- The state has a short description. -/
def Small : Prop := s.height + s.path.length ≤ N + 1 ∧ s.word < L.J ∧ s.done < L.J

/-- The invariant: the stored labels are right, and the sequence is not hereditarily compressible. -/
structure Valid : Prop where
  small : s.Small
  stored : L.Compresses G s.height (s.sequence G) s.done s.roots
  fails : ¬L.Hereditary G s.height (s.sequence G)

variable {G s}

theorem remaining_lt {s' : L.State} (lower : s'.height < s.height) (lt : s.done < L.J) : s'.remaining < s.remaining := by
  have := Nat.mul_le_mul_right L.J lower
  rw [Nat.succ_mul] at this
  unfold remaining
  omega

theorem Valid.half (valid : s.Valid G) {b : F2} (h : s.height ≠ 0 ∧ s.verdicts G b = none) :
    (s.half b).Valid G ∧ (s.half b).remaining < s.remaining := by
  obtain ⟨short, word, done⟩ := valid.small
  have total : (s.half b).height + (s.half b).path.length = s.height + s.path.length := by
    simp only [State.half, List.length_append, List.length_singleton]; omega
  have single : (s.half b).sequence G = fun _ _ => (s.current G).half b := by
    funext l τ path
    rw [sequence, total]
    simp [State.half, current, sequence, Word.half]
  refine ⟨⟨⟨total ▸ short, ?_, L.J_pos⟩, fun _ lt => absurd lt (Nat.not_lt_zero _), single ▸ not_hereditary_of_verdict h.2⟩,
    remaining_lt (Nat.sub_one_lt h.1) done⟩
  dsimp only [State.half]
  split <;> assumption

theorem Valid.advance (valid : s.Valid G) {τ : Str N} (root : IsRoot G s.height (s.current G) τ) :
    (s.advance τ).Valid G ∧ (s.advance τ).remaining < s.remaining := by
  obtain ⟨short, word, done⟩ := valid.small
  have stored := valid.stored.store done root
  unfold State.advance
  split
  · next lt => exact ⟨⟨⟨short, word, lt⟩, stored, valid.fails⟩, by simp only [remaining]; omega⟩
  · rw [show s.done + 1 = L.J by omega] at stored
    have broken : ¬L.ChainCompresses G s.height (L.store s.roots s.done τ) := fun chain => valid.fails ⟨_, stored, chain⟩
    have pos : s.height ≠ 0 := fun zero => broken (by rw [zero]; trivial)
    refine ⟨⟨⟨by simp [whole]; omega, L.J_pos, L.J_pos⟩, fun _ lt => absurd lt (Nat.not_lt_zero _), ?_⟩,
      remaining_lt (Nat.sub_one_lt pos) done⟩
    have derived (τs) : (whole L (s.height - 1) τs).sequence G = L.derived G (s.height - 1) τs := by
      funext l τ path
      rw [sequence, ite_eq_left (show (whole L (s.height - 1) τs).height + (whole L (s.height - 1) τs).path.length ≤ N by
        change s.height - 1 ≤ N; omega)]
      rfl
    rw [show s.height = s.height - 1 + 1 by omega] at broken
    rwa [derived]

/-- A step keeps the invariant and makes progress, or outputs a string outside the range. -/
theorem Valid.step (valid : s.Valid G) :
    (s.step G).elim (fun s' => s'.Valid G ∧ s'.remaining < s.remaining) (· ∉ Set.range G) := by
  unfold State.step
  split
  · next h => exact valid.half h
  split
  · next h => exact valid.half h
  next left right =>
  cases found : first (G · = s.top G) with
  | none => exact fun ⟨x, hx⟩ => first_eq_none.1 found x hx
  | some τ =>
    refine valid.advance ?_
    rw [first_eq_some, top] at found
    by_cases zero : s.height = 0
    · rw [zero]; rwa [ite_eq_left zero] at found
    · rw [ite_eq_right zero] at found
      rw [show s.height = s.height - 1 + 1 by omega]
      refine ⟨_, fun b => ?_, found⟩
      obtain ⟨σ, hσ⟩ : ∃ σ, s.verdicts G b = some σ := Option.ne_none_iff_exists'.1 fun h => by
        rcases F2.eq_zero_or_one b with rfl | rfl
        exacts [left ⟨zero, h⟩, right ⟨zero, h⟩]
      rw [hσ]
      exact (verdict_eq_some.1 hσ).1

/-- The initial word has more different blocks than there are labels, so it is not compressible. -/
theorem valid_initial (τs : L.Roots) : (whole L (N + 1) τs).Valid G := by
  refine ⟨⟨le_rfl, L.J_pos, L.J_pos⟩, fun _ lt => absurd lt (Nat.not_lt_zero _), fun ⟨σs, r, _⟩ => ?_⟩
  have block (a : Str (N + 1)) : G (expand G (orZero σs 0) (List.ofFn a)) = ofList L.B (List.ofFn a) := by
    refine ((r 0 L.J_pos).block L.room_lt.le (List.length_ofFn (f := a))).trans ?_
    simp [sequence, whole, initial, Nat.not_succ_le_self]
  have inj : Function.Injective fun a : Str (N + 1) => expand G (orZero σs 0) (List.ofFn a) := fun a a' eq => by
    have same := (block a).symm.trans ((congrArg G eq).trans (block a'))
    rw [← ofList_ofFn a, ← ofList_ofFn a']
    exact funext fun i => congrFun same ⟨i, by have := L.room_lt; omega⟩
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact absurd this (Nat.pow_lt_pow_succ Nat.one_lt_two).not_ge

end State

variable (G : Str N → Str L.B)

/-- The search after `i` steps. -/
def search (i : ℕ) : L.State ⊕ Str L.B :=
  (Sum.elim (State.step G) .inr)^[i] (.inl (.whole L (N + 1) fun _ _ => 0))

/-- The string at which the search ends. -/
def solve : Str L.B := (L.search G ((N + 2) * L.J)).elim (fun _ _ => 0) fun y => y

theorem search_valid (i : ℕ) :
    (L.search G i).elim (fun s => s.Valid G ∧ s.remaining + i ≤ (N + 2) * L.J) (· ∉ Set.range G) := by
  induction i with
  | zero => exact ⟨State.valid_initial _, (Nat.succ_mul (N + 1) L.J).ge⟩
  | succ i ih =>
    rw [search, Function.iterate_succ_apply', ← search]
    revert ih
    rcases L.search G i with s | y
    · rintro ⟨valid, time⟩
      have next := valid.step
      rw [Sum.elim_inl]
      revert next
      rcases s.step G with s' | y
      · exact fun next => ⟨next.1, by have := next.2; omega⟩
      · exact id
    · exact id

/-- **Claim 8.17, first part.** The search ends at a string outside the range. -/
theorem solve_notMem : L.solve G ∉ Set.range G := by
  have last := L.search_valid G ((N + 2) * L.J)
  rw [solve]
  revert last
  rcases L.search G ((N + 2) * L.J) with s | y
  · rintro ⟨valid, time⟩
    have := valid.small.2.2
    unfold State.remaining at time
    omega
  · exact id

end Layout

end RangeAvoidance
