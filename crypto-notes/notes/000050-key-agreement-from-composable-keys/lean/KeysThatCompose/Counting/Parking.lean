import KeysThatCompose.Counting.Tokens

/-!
# The parking lemma

Cars drive down a street one after another. Whenever a car stands in a spot where an earlier car stands too, it also
stands somewhere further on. If there are more cars than spots, then some car stands at the end of the street.

This file makes that argument into a derivation, for any literals that say "this car stands here". We call these the
*entries*. At first an entry has the color of its car, and the first line says that the true entries have more colors
than there are spots. We go through the entries in order, and give each the color of its spot. By
`Reweighing.valid_recolor` this loses no color, except when two cars meet, and then the later one drives on. In the end
only the entries at the end of the street still have the colors of cars, so one of them is true.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Derivations Finset Function

variable {ι F G X S : Type}

/-! ## Streets -/

/-- Two rounds of inference that lead from a conjunction to a disjunction of entries. -/
structure Deduction (ι G X S : Type) where
  first : Inference G X (Option S)
  middle : Literal G
  second : Inference G X (Option S)
  target : Option S → ι

/-- The colors `1, …, spots` are those of the spots, larger ones are those of the cars, and 0 is no color. -/
structure Street (ι G X S : Type) where
  literal : ι → Literal G
  /-- The order in which the entries are treated. -/
  rank : ι → ℕ
  spots : ℕ
  /-- The color of an entry before it is treated: its car, or 0 if the entry is not used. -/
  before : ι → ℕ
  /-- Its color afterwards: its spot, or 0 where cars cannot park, or still its car at the end of the street. -/
  after : ι → ℕ
  /-- How the second entry drives on when it meets the first. -/
  deduce : ι → ι → Deduction ι G X S
  /-- How anyone can read the value of an entry at the end of the street. -/
  look : ι → (F2 → X) → F2

/-- Field elements for the colors `0, …, size`, and the additive map that `reweigh` needs. -/
structure Palette (F : Type) [Field F] (size : ℕ) where
  color : ℕ → F
  zero : color 0 = 0
  distinct : Set.InjOn color (Set.Iic size)
  θ : F →+ F2
  one : θ 1 = 1

namespace Street
variable (s : Street ι G X S)

abbrev Parks (e : ι) : Prop := 0 < s.after e ∧ s.after e ≤ s.spots

/-- The entry `e` has to drive on because of the earlier entry `e'` in the same spot. Where cars cannot park, it has to
drive on in any case, and we say that it meets itself. -/
abbrev Meets [DecidableEq ι] (e' e : ι) : Prop :=
  if s.Parks e then s.rank e' < s.rank e ∧ s.after e' = s.after e else e' = e ∧ s.after e ≠ s.before e

/-- The colors when the entries of rank below `t` have been treated. -/
def colorAt (t : ℕ) (e : ι) : ℕ := if s.rank e < t then s.after e else s.before e

/-- The colors of conjunctions while the entry of rank `t` is treated. -/
def colorDuring [DecidableEq ι] (t : ℕ) (p : ι × ι) : ℕ :=
  if s.rank p.2 = t ∧ s.Meets p.1 p.2 then s.before p.2 else if p.1 = p.2 then s.colorAt (t + 1) p.1 else 0

end Street

variable [Group G] [MulAction G X] {x : X}

/-- From `P` and `Q` the deduction leads to entries that all satisfy `allowed`. -/
structure Deduction.Valid (d : Deduction ι G X S) (x : X) (P Q : Literal G) (literal : ι → Literal G)
    (allowed : ι → Prop) : Prop where
  conjunctive : d.first.either = 0 ∧ d.second.either = 0
  first : d.first.Valid x P Q fun _ => d.middle
  mask : IsMask d.middle.mask
  second : ∃ R, d.second.Valid x d.middle d.middle R ∧ ∀ τ ∈ d.second.slots, literal (d.target τ) = R τ
  allowed : ∀ τ ∈ d.second.slots, allowed (d.target τ)

/-- An inference of one round whose conclusion is the entry `e`, with the literal `P`. -/
def Deduction.inOneRound (x : X) (I : Inference G X (Option S)) (P : Literal G) (e : ι) : Deduction ι G X S :=
  ⟨I, P, .keep x P, fun _ => e⟩

theorem Deduction.valid_inOneRound {I : Inference G X (Option S)} {P Q : Literal G} {literal : ι → Literal G}
    {allowed : ι → Prop} {e : ι} (conjunctive : I.either = 0) (h : I.Valid x P Q fun _ => literal e)
    (mask : IsMask (literal e).mask) (he : allowed e) : (inOneRound x I (literal e) e).Valid x P Q literal allowed :=
  ⟨⟨conjunctive, rfl⟩, h, mask, ⟨_, Inference.valid_keep mask, fun _ _ => rfl⟩, fun _ _ => he⟩

namespace Street
variable [DecidableEq ι] (s : Street ι G X S)

/-- The hypotheses of the parking lemma, for colors up to `size`. -/
structure Valid (x : X) (size : ℕ) : Prop where
  masks : ∀ e, IsMask (s.literal e).mask
  rank : Injective s.rank
  before : ∀ e, s.before e = 0 ∨ s.spots < s.before e ∧ s.before e ≤ size
  after : ∀ e, s.after e = s.before e ∨ s.after e ≤ s.spots ∧ s.before e ≠ 0
  /-- When two entries meet, a later entry of the second car is true. -/
  drivesOn : ∀ e' e, s.Meets e' e → (s.deduce e' e).Valid x (s.literal e') (s.literal e) s.literal
    fun next => s.before next = s.before e ∧ s.rank e < s.rank next

/-! ## The derivation -/

/-- While the entry of rank `t` is treated, it drives on from each meeting. Every other entry stays as it is. -/
def deductionAt (x : X) (t : ℕ) (p : ι × ι) : Deduction ι G X S :=
  if s.rank p.2 = t ∧ s.Meets p.1 p.2 then s.deduce p.1 p.2
  else .inOneRound x (.keep x (s.literal p.1)) (s.literal p.1) p.1

variable {s} {size : ℕ} in
theorem Valid.deductionAt (h : s.Valid x size) (t : ℕ) (p : ι × ι) :
    (s.deductionAt x t p).Valid x (s.literal p.1) (s.literal p.2) s.literal
      fun next => s.colorDuring t p ≠ 0 → s.colorAt (t + 1) next = s.colorDuring t p := by
  by_cases meet : s.rank p.2 = t ∧ s.Meets p.1 p.2
  · simp only [Street.deductionAt, colorDuring, ite_eq_left meet]
    have drives := h.drivesOn _ _ meet.2
    refine { drives with allowed := fun τ hτ _ => ?_ }
    obtain ⟨car, later⟩ := drives.allowed τ hτ
    rw [colorAt, ite_eq_right (by omega), car]
  · simp only [Street.deductionAt, colorDuring, ite_eq_right meet]
    exact Deduction.valid_inOneRound rfl (Inference.valid_keep (h.masks _)) (h.masks _) (by split_ifs <;> simp)

variable [Fintype ι] [Coded ι] [Field F] [DecidableEq F] {size : ℕ} (π : Palette F size)

/-- The entry of rank `t` gets the color of its spot, if it has one. -/
def reweighingAt (t : ℕ) : Reweighing ι F :=
  ((allOf ι).find? fun e => s.rank e = t ∧ s.Parks e).elim .same
    fun e => .recolor (fun e' => π.color (s.colorAt t e')) e (π.color (s.after e))

variable {s} in
theorem Valid.reweighingAt (h : s.Valid x size) (t : ℕ) :
    (s.reweighingAt π t).Valid (s.spots + 1) (fun e => π.color (s.colorAt t e))
      fun p => π.color (s.colorDuring t p) := by
  unfold Street.reweighingAt
  cases found : (allOf ι).find? fun e => s.rank e = t ∧ s.Parks e with
  | none =>
    refine Reweighing.valid_same fun e => congrArg π.color ?_
    have idle : ¬(s.rank e = t ∧ s.Parks e) := by simpa using List.find?_eq_none.1 found e (mem_allOf e)
    simp only [colorDuring, colorAt, Meets]
    grind
  | some e₀ =>
    obtain ⟨rfl, parks⟩ : s.rank e₀ = t ∧ s.Parks e₀ := by simpa using List.find?_some found
    have before := h.before e₀
    have after := h.after e₀
    have nonzero {i : ℕ} (pos : 0 < i) (le : i ≤ size) : π.color i ≠ 0 :=
      fun eq => pos.ne' (π.distinct le size.zero_le (eq.trans π.zero.symm))
    refine Reweighing.valid_recolor ?_ (nonzero parks.1 (by omega)) (fun e => ?_) fun e same => ?_
    · rw [colorAt, ite_eq_right (lt_irrefl _)]
      exact nonzero (by omega) (by omega)
    · rw [update_apply, ← apply_ite π.color]
      have rank := @h.rank e e₀
      exact congrArg π.color (by simp only [colorDuring, colorAt, Meets]; grind)
    · have before' := h.before e
      have after' := h.after e
      replace same := π.distinct (by grind [colorAt]) (by grind) same
      exact congrArg π.color (by simp only [colorDuring, colorAt, Meets] at same ⊢; grind)

variable [Fintype F] [Algebra F2 F] [Fintype S] [DecidableEq S]

/-- Three wide rounds treat one entry: it is recolored, and then the conjunctions that arise are resolved in two steps.
To read the last line, Bob weakens it until no spot is left. -/
def wide (x : X) : WideDerivation (Token (ι × ι) F) F (Summary F) G X S where
  line q :=
    if q % 3 = 0 then
      thresholdLine (s.spots + 1) (diagonal fun e => π.color (s.colorAt (q / 3) e)) fun p b => s.literal (member b p)
    else
      thresholdLine (s.spots + 1) (fun p => π.color (s.colorDuring (q / 3) p))
        fun p b => if q % 3 = 1 then s.literal (member b p) else (s.deductionAt x (q / 3) p).middle
  round q :=
    if q % 3 = 0 then reweigh π.θ x s.literal (s.reweighingAt π (q / 3))
    else if q % 3 = 1 then
      rewrite (fun p => π.color (s.colorDuring (q / 3) p)) (fun p => (s.deductionAt x (q / 3) p).first) fun p _ => p
    else
      rewrite (fun p => π.color (s.colorDuring (q / 3) p)) (fun p => (s.deductionAt x (q / 3) p).second)
        fun p τ => ((s.deductionAt x (q / 3) p).target τ, (s.deductionAt x (q / 3) p).target τ)
  read held := π.θ <| ∑ e, (∑ y : F, s.look e (held ((e, e), y, false)) • y) *
    (π.color (s.after e) * ∏ i ∈ range s.spots, (1 - π.color (s.after e) / π.color (i + 1)))

theorem line_wide (t : ℕ) : (s.wide π x).line (3 * t) =
    thresholdLine (s.spots + 1) (diagonal fun e => π.color (s.colorAt t e)) fun p b => s.literal (member b p) := by
  simp [wide]

variable {s}

theorem Valid.masks_wide (h : s.Valid x size) (q : ℕ) (i : Token (ι × ι) F) :
    IsMask (((s.wide π x).line q).label i).mask := by
  simp only [wide]
  split_ifs
  exacts [h.masks _, h.masks _, (h.deductionAt _ _).mask]

/-- **The parking lemma, as a derivation:** every line follows from the one before. -/
theorem Valid.round_wide (h : s.Valid x size) (q : ℕ) :
    ((s.wide π x).round q).Valid x ((s.wide π x).line q) ((s.wide π x).line (q + 1)) := by
  have deduction := h.deductionAt (q / 3)
  obtain phase | phase | phase : (q % 3 = 0 ∧ (q + 1) % 3 = 1 ∧ (q + 1) / 3 = q / 3) ∨
      (q % 3 = 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 3 = q / 3) ∨
      (q % 3 = 2 ∧ (q + 1) % 3 = 0 ∧ (q + 1) / 3 = q / 3 + 1) := by omega
  all_goals simp only [wide, phase, Nat.reduceEqDiff, ↓reduceIte]
  · exact valid_reweigh π.one h.masks (h.reweighingAt π _)
  · exact valid_rewrite (fun p => (deduction p).conjunctive.1) (fun p => ⟨_, (deduction p).first, fun _ _ _ => rfl⟩)
      fun _ _ _ _ => rfl
  · refine valid_rewrite (fun p => (deduction p).conjunctive.2)
      (fun p => (deduction p).second.imp fun R hR => ⟨hR.1, fun τ hτ b => by cases b <;> exact hR.2 τ hτ⟩)
      fun p present τ hτ => ?_
    rw [diagonal, ite_eq_left rfl, (deduction p).allowed τ hτ fun zero => present (by rw [zero, π.zero])]

/-- The first line is true if entries of more cars than there are spots are true. -/
theorem Valid.first_wide (h : s.Valid x size) (T : Finset ι) (used : ∀ e ∈ T, s.before e ≠ 0)
    (cars : Set.InjOn s.before T) (many : s.spots < #T) :
    ∃ c, (1, c) ∈ ((s.wide π x).line 0).scheme ∧ ∀ i, c i ≠ 0 → member i.2.2 i.1 ∈ T := by
  have le (e : ι) : s.before e ≤ size := by have := h.before e; omega
  obtain ⟨u, shares, outside⟩ := exists_shares (fun e => π.color (s.before e)) 1 T
    (fun e he eq => used e he (π.distinct (le e) size.zero_le (eq.trans π.zero.symm)))
    fun e he e' he' eq => cars he he' (π.distinct (le e) (le e') eq)
  refine ⟨tokens (diagonal u), ?_, fun ⟨⟨e, e'⟩, y, b⟩ token => ?_⟩
  · rw [s.line_wide π 0]
    refine Shares.tokens_mem fun t ht => ?_
    simpa [moment_diagonal_color, diagonal, colorAt] using shares t (by omega)
  · obtain ⟨rfl, weight⟩ : e = e' ∧ u e ≠ 0 := by
      simp only [tokens, diagonal] at token
      grind
    cases b <;> exact not_imp_comm.1 (outside e) weight

/-- When all entries have been treated, the secret is determined by the entries at the end of the street. -/
theorem read_wide {T : ℕ} (done : ∀ e, s.rank e < T)
    (visible : ∀ e, s.spots < s.after e → ∀ pair v, (s.literal e).HeldBy x pair v → s.look e pair = v)
    (held : Holding (Token (ι × ι) F) X) (v : F2) (h : ((s.wide π x).line (3 * T)).HeldBy x held v) :
    (s.wide π x).read held = v := by
  rw [line_wide] at h
  obtain ⟨c, hc, holds⟩ := h
  have shares : Shares (s.spots + 1) (fun e => π.color (s.after e)) (v • 1) fun e => total c (e, e) := fun t ht => by
    simpa only [moment_diagonal_color, colorAt, done, ite_true] using hc.2 t ht
  have bit : π.θ (v • 1) = v := by rcases F2.eq_zero_or_one v with rfl | rfl <;> simp [π.one]
  rw [← bit, shares.secret_eq fun i => π.color (i + 1)]
  refine congrArg π.θ (sum_congr rfl fun e _ => ?_)
  by_cases atEnd : s.spots < s.after e
  · simp only [total, fun y => visible e atEnd _ _ (holds ((e, e), y, false))]
  · by_cases zero : π.color (s.after e) = 0
    · simp [zero]
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero fun eq : s.after e = 0 => zero (eq ▸ π.zero)
      rw [prod_eq_zero (i := i) (mem_range.2 (by omega)) (by rw [← hi, div_self zero, sub_self])]
      simp

end Street
end KeysThatCompose.Counting
