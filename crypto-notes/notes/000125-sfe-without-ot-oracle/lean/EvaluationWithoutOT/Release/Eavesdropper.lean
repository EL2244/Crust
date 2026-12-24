import EvaluationWithoutOT.Release.Oracle
import EvaluationWithoutOT.Learner.Queries

/-!
# What Eve does with one exchange of tags (Sections 2.3 and 7.3)

A *stem* lacks the last `d` tags of each role. When Eve opens a stem, she calls `eval` on all its completions. With the
keys that she knows, she also reads the tags along these completions and at the words that she has noted. A party that
calls `eval` on a stem that is not open pretends that the tags of every role whose key it lacks are wrong.
-/

noncomputable section
namespace EvaluationWithoutOT.Release
variable {Z : Type} (E : Release Z) (d : ℕ) {st st' : Status} {x y : Word → ℕ}

/-- The complete words whose stems are open. -/
def completions (st : Status) : Set Word := {w | E.Complete w ∧ E.stem d w ∈ st.opened}

/-- Eve's requests. -/
def Wanted (st : Status) : Request → Prop
  | .tag u => u.length < 2 * E.n + 2 ∧ (u ∈ st.noted ∨ ∃ w ∈ E.completions d st, u <+: w)
  | .eval w => w ∈ E.completions d st

open Classical in
/-- The answers of a party that has the keys of the roles `has`. -/
def pretend (opened : Set Word) (has shown : Set Role) : Request → (Word → ℕ) → Reply Z
  | .tag w, x => E.serve shown (.tag w) x
  | .eval w, x => E.verdict fun j => if j ∈ has ∨ E.stem d w ∈ opened then E.report j w x else none

open Classical in
/-- The answers to Eve's requests. -/
def observe (st : Status) (x : Word → ℕ) (r : Request) : Option (Reply Z) :=
  if E.Wanted d st r then some (E.serve st.known r x) else none

def analysis : Analysis Word Request (Reply Z) (Request → Option (Reply Z)) where
  allowed := Set.univ
  word r := r.word.take (2 * E.n + 2)
  obtained _ := []
  Authentic := E.Authentic
  stem := E.stem d
  pretend := E.pretend d
  observe := E.observe d

/-- A pretended answer is wrong only if the party has guessed the last tags of a role. -/
theorem faithful : (E.analysis d).Faithful E.service := by
  rintro opened has shown - (w | w) - x honest
  · rfl
  simp only [analysis, service, pretend, serve]
  refine congrArg E.verdict (funext fun j => ?_)
  split_ifs with h
  · rfl
  refine (ite_eq_right fun authentic => h (.inr (honest w ?_ j (fun hj => h (.inl hj)) authentic))).symm
  exact List.prefix_take_iff.2 ⟨List.prefix_refl w, authentic.1.1.le⟩

/-! ## What Eve knows -/

/-- Eve cannot tell the two sessions apart. -/
structure LookAlike (st : Status) (x y : Word → ℕ) : Prop where
  tag : ∀ u, E.Wanted d st (.tag u) → turn u.length ∈ st.known → x u = y u
  eval : ∀ w ∈ E.completions d st, E.verdict (E.report · w x) = E.verdict (E.report · w y)

variable {E d}

theorem observe_eq_iff : E.observe d st x = E.observe d st y ↔ E.LookAlike d st x y := by
  refine ⟨fun h => ⟨fun u hu known => ?_, fun w (hw : E.Wanted d st (.eval w)) => ?_⟩, fun h => funext fun r => ?_⟩
  · simpa [observe, serve, hu, hu.1, known] using congrFun h (.tag u)
  · simpa [observe, serve, hw] using congrFun h (.eval w)
  · unfold observe
    split_ifs with wanted
    swap; rfl
    cases r with
    | tag u =>
      simp only [serve]
      split_ifs with readable
      exacts [by rw [h.tag u wanted readable.2], rfl]
    | eval w => exact congrArg some (h.eval w wanted)

theorem LookAlike.symm (h : E.LookAlike d st x y) : E.LookAlike d st y x :=
  observe_eq_iff.1 (observe_eq_iff.2 h).symm

theorem LookAlike.trans {z : Word → ℕ} (h : E.LookAlike d st x y) (h' : E.LookAlike d st y z) : E.LookAlike d st x z :=
  observe_eq_iff.1 ((observe_eq_iff.2 h).trans (observe_eq_iff.2 h'))

/-- What Eve sees now includes all that she saw before. -/
theorem LookAlike.of_isPublic {P : (Word → ℕ) → Prop} (h : E.LookAlike d st x y) (hP : (E.analysis d).IsPublic st P)
    (holds : P x) : P y :=
  hP x y holds fun st' before =>
    have sub (w) (hw : w ∈ E.completions d st') : w ∈ E.completions d st := ⟨hw.1, before.opened hw.2⟩
    observe_eq_iff.2 ⟨fun u hu known =>
      h.tag u ⟨hu.1, hu.2.imp (fun noted => before.noted noted) fun ⟨w, hw, pre⟩ => ⟨w, sub w hw, pre⟩⟩
        (before.known known),
      fun w hw => h.eval w (sub w hw)⟩

/-- Beyond what Eve knows, a party's answers depend only on the tags of its own roles at the words that it has
presented. -/
theorem LookAlike.explains {a : Dealings Request (Reply Z)} (h : E.LookAlike d st x y)
    (ha : (E.analysis d).Possible st a)
    (own : ∀ u ∈ (E.analysis d).presented a, u.length < 2 * E.n + 2 → turn u.length ∈ a.has → x u = y u)
    (hx : (E.analysis d).Explains a x) : (E.analysis d).Explains a y := by
  intro c hc
  obtain ⟨-, opened, shown, has⟩ := ha.calls c hc
  have same (u : Word) (pre : u <+: c.req.word) (short : u.length < 2 * E.n + 2) (role : turn u.length ∈ c.has) :
      y u = x u := (own u ⟨c, hc, List.prefix_take_iff.2 ⟨pre, short.le⟩⟩ short (has role)).symm
  refine Eq.trans (?_ : E.pretend d _ _ _ _ y = E.pretend d _ _ _ _ x) (hx c hc)
  generalize c.req = r at same
  cases r with
  | tag w =>
    simp only [pretend, serve]
    split_ifs with readable
    exacts [congrArg _ (same w (List.prefix_refl w) readable.1 (shown readable.2)), rfl]
  | eval w =>
    by_cases isOpen : E.stem d w ∈ c.opened
    · simp only [pretend, isOpen, or_true, ite_true]
      by_cases complete : E.Complete w
      · exact (h.eval w ⟨complete, opened isOpen⟩).symm
      · simp [report, Authentic, complete]
    · simp only [pretend]
      refine congrArg E.verdict (funext fun j => ?_)
      split_ifs with hj
      exacts [E.report_congr fun u pre short role => same u pre short (role ▸ hj.resolve_right isOpen), rfl]

/-! ## Eve's work -/

variable (E d) in
/-- A stem has about `2 ^ (2 B d)` completions. -/
theorem observable {m c : ℕ} (few : st.Few m) (enough : m * ((2 ^ E.B + 1) ^ (2 * d) * ((2 * E.n + 3) * 2)) ≤ c) :
    Observable E.service st.known c (E.observe d st) := by
  classical
  obtain ⟨F, card, words⟩ := Few.exists_finset few
  let all : Finset Request :=
    (F ×ˢ wordsUpTo (2 ^ E.B) (2 * d) ×ˢ Finset.range (2 * E.n + 3) ×ˢ Finset.range 2).image fun p =>
      if p.2.2.2 = 0 then .tag ((p.1 ++ p.2.1).take p.2.2.1) else .eval ((p.1 ++ p.2.1).take p.2.2.1)
  have listed (s v u : Word) (hs : s ∈ F) (hv : v ∈ wordsUpTo (2 ^ E.B) (2 * d)) (pre : u <+: s ++ v)
      (short : u.length < 2 * E.n + 3) : .tag u ∈ all ∧ .eval u ∈ all :=
    ⟨Finset.mem_image.2 ⟨(s, v, u.length, 0), by simp [hs, hv, short], by simp [← List.prefix_iff_eq_take.1 pre]⟩,
      Finset.mem_image.2 ⟨(s, v, u.length, 1), by simp [hs, hv, short], by simp [← List.prefix_iff_eq_take.1 pre]⟩⟩
  have along (w u : Word) (hw : w ∈ E.completions d st) (pre : u <+: w) : .tag u ∈ all ∧ .eval u ∈ all :=
    listed (E.stem d w) (w.drop (2 * (E.n - d) + 2)) u (words.subset (.inr hw.2))
      (mem_wordsUpTo (by rw [List.length_drop, hw.1.1]; omega) fun m hm => hw.1.2 m (List.mem_of_mem_drop hm))
      (by rwa [stem, List.take_append_drop]) (by have := pre.length_le; have := hw.1.1; omega)
  have covers : ∀ r, E.Wanted d st r → r ∈ all
    | .tag u, ⟨short, .inl noted⟩ =>
      (listed u [] u (words.subset (.inl noted)) (mem_wordsUpTo (by simp) (by simp)) (by simp) (by omega)).1
    | .tag u, ⟨_, .inr ⟨w, hw, pre⟩⟩ => (along w u hw pre).1
    | .eval w, hw => (along w w hw (List.prefix_refl w)).2
  refine ⟨fun o r => if E.Wanted d st r then some (o r) else none,
    (Queryable.of_finset all (fun _ _ => Nat.zero_le c) fun o o' same => funext fun r => ?_).of_le
      (Finset.card_image_le.trans (le_trans ?_ enough)), fun _ => rfl⟩
  · split_ifs with wanted
    exacts [congrArg _ (same r (covers r wanted)), rfl]
  · simp only [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul card (Nat.mul_le_mul_right _ (card_wordsUpTo ..))

end EvaluationWithoutOT.Release
