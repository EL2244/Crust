import ConcreteGap.Cut.Rule.Defs
import Shared.Probability.Measure.Measurable

/-!
# Rules that pass messages

A vertex knows its value only roughly, through its *type*. Where the value is far from zero the vertex is *pinned*, and
sends the largest or the smallest message. Any other vertex adds the messages of its two children and an offset for its
type, and sends a function of this sum. If all these functions are increasing and odd, the last message is the vote of a
monotone rule.
-/

namespace ConcreteGap.Messages

/-- One round of message passing. -/
structure Round where
  /-- What a vertex of each type adds to the messages that it receives. -/
  offset : ℤ → ℤ
  /-- The message that it sends, as a function of the sum. -/
  send : ℤ → ℤ
  /-- The message of a vertex that is pinned to the positive side. -/
  top : ℤ

/-- The values in `(τ h, (τ + 1) h]` have the type `τ`. So the opposite of this type is `-1 - τ`. -/
noncomputable def typeOf (h y : ℝ) : ℤ := -1 - ⌊-y / h⌋

/-- The `2 N` types that are not pinned. -/
abbrev Free (N : ℕ) (τ : ℤ) : Prop := -N ≤ τ ∧ τ < N

/-- The message of a vertex of type `τ`, if those of its children add up to `s`. -/
def Round.message (U : Round) (N : ℕ) (τ s : ℤ) : ℤ :=
  if Free N τ then U.send (s + U.offset τ) else if 0 ≤ τ then U.top else -U.top

/-- The message that the root of a branch sends. The rounds are listed from the last to the first. -/
noncomputable def run (h : ℝ) (N : ℕ) : List Round → Branch → ℤ
  | [], _ => 0
  | U :: Us, Y => U.message N (typeOf h (Y [])) (run h N Us (fun w => Y (false :: w)) + run h N Us fun w => Y (true :: w))

/-- The round treats the two signs alike. -/
structure Round.IsOdd (U : Round) : Prop where
  offset : ∀ τ, U.offset (-1 - τ) = -U.offset τ
  send : ∀ x, U.send (-x) = -U.send x

/-- Larger types and larger messages lead to larger messages. -/
structure Round.IsMonotone (U : Round) : Prop where
  offset : Monotone U.offset
  send : Monotone U.send
  le_top : ∀ x, |U.send x| ≤ U.top

variable {h : ℝ} {N : ℕ} {U : Round} {Us : List Round}

theorem le_typeOf (pos : 0 < h) {y : ℝ} {τ : ℤ} : τ ≤ typeOf h y ↔ τ * h < y := by
  have : τ ≤ typeOf h y ↔ ⌊-y / h⌋ < -τ := by unfold typeOf; omega
  rw [this, Int.floor_lt, div_lt_iff₀ pos, Int.cast_neg, neg_mul, neg_lt_neg_iff]

theorem typeOf_eq (pos : 0 < h) {y : ℝ} {τ : ℤ} : typeOf h y = τ ↔ τ * h < y ∧ y ≤ (τ + 1) * h := by
  have next := le_typeOf pos (y := y) (τ := τ + 1)
  push_cast at next
  rw [← not_lt, ← next, ← le_typeOf pos]
  omega

theorem typeOf_mono (pos : 0 < h) : Monotone (typeOf h) := fun _ _ le =>
  (le_typeOf pos).2 (((le_typeOf pos).1 le_rfl).trans_le le)

theorem typeOf_neg_le (pos : 0 < h) (y : ℝ) : typeOf h (-y) ≤ -1 - typeOf h y := by
  have : ¬-typeOf h y ≤ typeOf h (-y) := by
    rw [le_typeOf pos, Int.cast_neg]
    linarith [(le_typeOf pos (y := y)).1 le_rfl]
  omega

@[fun_prop] theorem measurable_typeOf (h : ℝ) : Measurable (typeOf h) :=
  (Measurable.of_discrete (f := fun n : ℤ => -1 - n)).comp (by fun_prop : Measurable fun y : ℝ => ⌊-y / h⌋)

theorem Round.IsOdd.message (odd : U.IsOdd) (τ s : ℤ) : U.message N (-1 - τ) (-s) = -U.message N τ s := by
  simp only [Round.message, odd.offset, ← neg_add, odd.send, Free]
  omega

theorem Round.IsMonotone.abs_message_le (mono : U.IsMonotone) (τ s : ℤ) : |U.message N τ s| ≤ U.top := by
  have := abs_le.1 (mono.le_top (s + U.offset τ))
  simp only [abs_le, Round.message, Free]
  omega

theorem Round.IsMonotone.message (mono : U.IsMonotone) {τ τ' s s' : ℤ} (types : τ ≤ τ') (sums : s ≤ s') :
    U.message N τ s ≤ U.message N τ' s' := by
  have := mono.send (add_le_add sums (mono.offset types))
  have := abs_le.1 (mono.le_top (s + U.offset τ))
  have := abs_le.1 (mono.le_top (s' + U.offset τ'))
  simp only [Round.message, Free]
  omega

/-- Any function of two measurable integers is measurable. -/
theorem measurable_of_two_integers {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] (φ : ℤ → ℤ → β) {a b : Ω → ℤ}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun x => φ (a x) (b x) :=
  ha.select (f := fun i x => φ i (b x)) fun i => (Measurable.of_discrete (f := φ i)).comp hb

/-- The same for three. -/
theorem measurable_of_integers {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] (φ : ℤ → ℤ → ℤ → β) {a b c : Ω → ℤ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) : Measurable fun x => φ (a x) (b x) (c x) :=
  ha.select (f := fun i x => φ i (b x) (c x)) fun i => measurable_of_two_integers (φ i) hb hc

@[fun_prop] theorem measurable_run (h : ℝ) (N : ℕ) (Us : List Round) : Measurable (run h N Us) := by
  induction Us with
  | nil => exact measurable_const
  | cons U Us ih =>
    have subtree (b : Bool) : Measurable fun Y : Branch => run h N Us fun w => Y (b :: w) := ih.comp (by fun_prop)
    exact measurable_of_integers (fun τ m n => U.message N τ (m + n)) (by fun_prop) (subtree false) (subtree true)

theorem run_local {Y Y' : Branch} (same : ∀ w, w.length < Us.length → Y w = Y' w) : run h N Us Y = run h N Us Y' := by
  induction Us generalizing Y Y' with
  | nil => rfl
  | cons U Us ih =>
    have subtree (b : Bool) := ih fun w short => same (b :: w) (Nat.succ_lt_succ short)
    rw [run, run, same [] (Nat.succ_pos _), subtree, subtree]

theorem run_mono (pos : 0 < h) (mono : ∀ U ∈ Us, U.IsMonotone) : Monotone (run h N Us) := by
  induction Us with
  | nil => exact fun _ _ _ => le_rfl
  | cons U Us ih =>
    obtain ⟨last, earlier⟩ := List.forall_mem_cons.1 mono
    exact fun Y Y' le => last.message (typeOf_mono pos (le []))
      (add_le_add (ih earlier fun w => le _) (ih earlier fun w => le _))

theorem run_neg_le (pos : 0 < h) (mono : ∀ U ∈ Us, U.IsMonotone) (odd : ∀ U ∈ Us, U.IsOdd) (Y : Branch) :
    run h N Us (-Y) ≤ -run h N Us Y := by
  induction Us generalizing Y with
  | nil => exact le_rfl
  | cons U Us ih =>
    rw [List.forall_mem_cons] at mono odd
    rw [run, run, ← odd.1.message, neg_add]
    exact mono.1.message (typeOf_neg_le pos _) (add_le_add (ih mono.2 odd.2 _) (ih mono.2 odd.2 _))

/-- Odd and monotone rounds make a monotone rule. -/
noncomputable def rule (pos : 0 < h) (N : ℕ) {R : ℕ} (length : Us.length = R + 1) (mono : ∀ U ∈ Us, U.IsMonotone)
    (odd : ∀ U ∈ Us, U.IsOdd) : MonotoneRule R where
  vote := run h N Us
  isLocal _ _ same := run_local fun w short => same w (by omega)
  monotone := run_mono pos mono
  measurable := by fun_prop
  odd Y := by linarith [run_neg_le (N := N) pos mono odd Y]

end ConcreteGap.Messages
