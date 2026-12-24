import EvaluationWithoutOT.Dealer.Referee
import EvaluationWithoutOT.Learner.OneSession

/-!
# The public knowledge of a dealer's session (Section 9.2)

Let `l` be the highest level that the parties can afford. The public knows the reply to the longest valid word that has
been opened. If the two keys are held by different parties, one of them may be a tag ahead. So the public is also told
what the dealer reveals one tag later, and what the referee has said by then.

A party pretends that a word is invalid if it contains a tag that is neither public nor its own.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer

variable (d : Dealer) {x y : Session} {i k k' l : ℕ} {w : Word} {opened opened' : Set Word} {has : Set Role}
  {st : Status} {ρ ρ' : Finset ℕ}

/-- The referee takes part only in sessions whose keys are private and belong to different parties. -/
structure Refereed (st : Status) : Prop where
  split : st.split
  unknown : st.known = ∅

/-- The referee's stage when the level `l` has seen `k` tags. -/
def stage (l k : ℕ) : ℕ := d.published l k + d.phase k

/-- One tag later, if there is another. -/
def next (k : ℕ) : ℕ := min (k + 1) d.length

/-- The public knowledge of a session. -/
structure Observation where
  /-- The length of the longest valid word that has been opened. This is the paper's current word. -/
  position : ℕ
  /-- The reply to that word, with the keys that are known. -/
  reply : Reply
  /-- In a refereed session, what is revealed one tag later and what the referee has said by then. -/
  ahead : Option (Revealed × (ℕ → Option (Finset (Role × ℕ))))

instance : Inhabited Observation := ⟨0, ⟨[], default, default, 0, default⟩, none⟩

open Classical in
/-- The public knowledge, if the referee speaks in the steps `ρ`. -/
def observeWith (l : ℕ) (ρ : Finset ℕ) (st : Status) (x : Session) : Observation :=
  let k := d.position st.opened x
  ⟨k, d.reply st.known l (d.reach st.known k) x,
    if Refereed st then some (d.revealed l (d.next k) x, statements ρ (d.stage l (d.next k)) (backup x)) else none⟩

/-- Each tag of the word is the party's own or has been opened. -/
def Recognized (opened : Set Word) (has : Set Role) (w : Word) : Prop :=
  ∀ i < w.length, turn i ∉ has → w.take (i + 1) ∈ opened

open Classical in
/-- The analysis of a session against parties who keep to the levels up to `l`. -/
def analysis (l : ℕ) : Analysis Addr Request (Option Reply) Observation where
  allowed := {r | min r.level d.levels ≤ l}
  word r := r.word.take d.length
  obtained a := (a.elim [] (·.tags)).take d.length
  Authentic j w x := ∃ i < d.length, turn i = j ∧ w = tags x (i + 1)
  stem w := w
  pretend opened has shown r x := if Recognized opened has r.word then d.serve shown r x else none
  observe st x := d.observeWith l (d.speaks x) st x

/-- The public cannot tell the two sessions apart. -/
abbrev LookAlike (l : ℕ) (st : Status) (x y : Session) : Prop :=
  (d.analysis l).observe st x = (d.analysis l).observe st y

/-- The parts of the public knowledge agree, if `x` is at the position `k`. -/
structure SameSight (l k : ℕ) (st : Status) (ρ ρ' : Finset ℕ) (x y : Session) : Prop where
  position : d.position st.opened y = k
  reply : d.reply st.known l (d.reach st.known k) x = d.reply st.known l (d.reach st.known k) y
  ahead : Refereed st → d.revealed l (d.next k) x = d.revealed l (d.next k) y
  said : Refereed st → statements ρ (d.stage l (d.next k)) (backup x) = statements ρ' (d.stage l (d.next k)) (backup y)

variable {d}

theorem observeWith_eq_iff (hk : d.position st.opened x = k) :
    d.observeWith l ρ st x = d.observeWith l ρ' st y ↔ d.SameSight l k st ρ ρ' x y := by
  simp only [observeWith, hk, Observation.mk.injEq]
  constructor
  · rintro ⟨rfl, reply, ahead⟩
    have both (h : Refereed st) := Prod.mk.inj (Option.some.inj ((ite_eq_left h).symm.trans (ahead.trans (ite_eq_left h))))
    exact ⟨rfl, reply, fun h => (both h).1, fun h => (both h).2⟩
  · rintro ⟨rfl, reply, ahead, said⟩
    refine ⟨rfl, reply, ?_⟩
    split_ifs with h
    exacts [by rw [ahead h, said h], rfl]

theorem next_le : d.next k ≤ d.length := Nat.min_le_right ..

theorem reach_empty : d.reach ∅ k = k := ite_eq_left id

theorem stage_mono (h : k ≤ k') : d.stage l k ≤ d.stage l k' :=
  Nat.add_le_add (d.phase_mono (by omega)) (d.phase_mono h)

/-- Publication lags behind the parties by at most one phase. -/
theorem published_lags (hl : l ≤ d.levels) (k : ℕ) : d.published l k ≤ d.phase k ∧ d.phase k ≤ d.published l k + 1 :=
  ⟨d.phase_mono (by omega), d.phase_le_succ (by omega)⟩

theorem stage_div_two (hl : l ≤ d.levels) (k : ℕ) : d.stage l k / 2 = d.published l k := by
  have := published_lags hl k; unfold stage; omega

theorem dealt_stage (hl : l ≤ d.levels) (k : ℕ) : dealt (d.stage l k) = d.phase k + 1 := by
  have := published_lags hl k; unfold stage dealt; omega

theorem stage_le (hl : l ≤ d.levels) (k : ℕ) : d.stage l k ≤ 2 * d.phase k := by
  have := published_lags hl k; unfold stage; omega

/-- Beyond the opened words, a party recognizes no tag of a role whose key it lacks. -/
theorem Recognized.length_le (h : Recognized opened' has w) (sub : opened' ⊆ opened) (valid : d.Valid w x)
    (le : d.position opened x ≤ i) (stop : turn i ∉ has) : w.length ≤ i := by
  by_contra long
  have long := Nat.lt_of_not_le long
  have := le_position (words := opened) (Nat.le_trans long valid.1) (valid.take long ▸ sub (h i long stop))
  omega

/-- A party learns no more than the reply at the furthest word that its keys can reach from the opened ones. -/
theorem explains_congr {a : Dealings Request (Option Reply)} (possible : (d.analysis l).Possible st a)
    (hx : d.position st.opened x = k) (hy : d.position st.opened y = k)
    (same : d.reply a.has l (d.reach a.has k) x = d.reply a.has l (d.reach a.has k) y)
    (h : (d.analysis l).Explains a x) : (d.analysis l).Explains a y := by
  intro c hc
  obtain ⟨allowed, opened, shown, has⟩ := possible.calls c hc
  rw [← h c hc]
  simp only [analysis]
  split_ifs with known
  · refine (serve_congr same (fun _ h => has (shown h)) allowed fun valid => ?_).symm
    have le : k ≤ d.reach a.has k := le_reach _ (hx ▸ d.position_le ..)
    rcases d.reach_stops a.has k with e | stop
    · exact e.symm ▸ reach_le_length _ (valid.elim (·.1) (·.1))
    · have stop : turn (d.reach a.has k) ∉ c.has := fun h => stop (has h)
      exact reach_le (valid.elim (known.length_le opened · (by omega) stop) (known.length_le opened · (by omega) stop))
        fun h => stop (shown h)
  · rfl

/-- **Lemma 9.3(c), for one session.** A valid word is recognized, unless one of its tags has been guessed. -/
theorem faithful (d : Dealer) (l : ℕ) : (d.analysis l).Faithful d.service := by
  intro opened has shown _ r _ x honest
  by_cases h : Recognized opened has r.word
  · exact ite_eq_left h
  · refine (ite_eq_right h).trans (ite_eq_right fun valid : d.Valid r.word x => h fun i hi stop => ?_).symm
    refine honest _ ?_ _ stop ⟨i, Nat.lt_of_lt_of_le hi valid.1, rfl, valid.take hi⟩
    show _ <+: r.word.take d.length
    rw [List.take_of_length_le valid.1]
    exact List.take_prefix ..

end EvaluationWithoutOT.Dealer
