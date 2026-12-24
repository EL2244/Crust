import BrokenDesigns.Statements

/-!
# How many records could be wrong?

There are far too many ways to correct two dozen records to go through them. The proof has three steps.

1. Only the two-by-two table of sides and outcomes matters (`gap_of_table`).
2. After `n` corrections, its diagonal (special and broken, generic and unbroken) has lost at most `n` designs, and the other
   two entries have gained at most `n` (`table_within`).
3. Such losses and gains can only narrow the gap. So it is enough to check the `(n + 1)²` tables that have lost and gained
   exactly `n` (`gap_of_worst`), and the kernel does that.
-/

open Finset

namespace BrokenDesigns

variable {k n : ℕ}

/-! ## Two general facts -/

/-- When some members of a set get new labels, two labels lose at most that many members between them. -/
theorem losses_le {α β : Type} [DecidableEq α] [DecidableEq β] {S changed : Finset α} {f g : α → β}
    (h : ∀ a ∈ S, f a ≠ g a → a ∈ changed) {x y : β} (ne : x ≠ y) :
    (#{a ∈ S | f a = x} - #{a ∈ S | g a = x}) + (#{a ∈ S | f a = y} - #{a ∈ S | g a = y}) ≤ #changed := by
  refine (add_le_add (le_card_sdiff _ _) (le_card_sdiff _ _)).trans ?_
  rw [← card_union_of_disjoint]
  · refine card_le_card fun a => ?_
    simp only [mem_union, mem_sdiff, mem_filter]
    grind
  · simp only [disjoint_left, mem_sdiff, mem_filter]
    grind

/-- The rate of failure on a side with `a` failures and `b` survivors. -/
def share (a b : ℕ) : ℚ := a / (a + b : ℕ)

/-- The rate of failure grows with the failures and shrinks with the survivors. -/
theorem share_le_share {a b a' b' : ℕ} (ha : a ≤ a') (hb : b' ≤ b) : share a b ≤ share a' b' := by
  rcases a.eq_zero_or_pos with rfl | pos
  · rw [share, share, Nat.cast_zero, zero_div]
    positivity
  · rw [share, share, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))]
    exact_mod_cast show a * (a' + b') ≤ a' * (a + b) by linarith [Nat.mul_le_mul ha hb]

/-! ## Two-by-two tables -/

/-- The numbers of designs, by side and outcome. -/
structure TwoByTwo where
  (specialBroken specialUnbroken genericBroken genericUnbroken : ℕ)

namespace TwoByTwo

/-- Some generic designs are unbroken, and special designs are broken more than `k` times as often as generic ones. -/
abbrev Gap (t : TwoByTwo) (k : ℕ) : Prop :=
  0 < t.genericUnbroken ∧ k * share t.genericBroken t.genericUnbroken < share t.specialBroken t.specialUnbroken

/-- From `t` to `t'`, the diagonal loses at most `n` designs, and the other two entries gain at most `n`. -/
structure Within (t t' : TwoByTwo) (n : ℕ) : Prop where
  lost : (t.specialBroken - t'.specialBroken) + (t.genericUnbroken - t'.genericUnbroken) ≤ n
  gained : (t'.specialUnbroken - t.specialUnbroken) + (t'.genericBroken - t.genericBroken) ≤ n

/-- The diagonal loses `n` designs, of which `i` are special, and the other two entries gain `n`, of which `j` are special. -/
def worsen (t : TwoByTwo) (n i j : ℕ) : TwoByTwo where
  specialBroken := t.specialBroken - i
  genericUnbroken := t.genericUnbroken - (n - i)
  specialUnbroken := t.specialUnbroken + j
  genericBroken := t.genericBroken + (n - j)

theorem gap_of_worst {t t' : TwoByTwo} (worst : ∀ i ≤ n, ∀ j ≤ n, (t.worsen n i j).Gap k) (near : t.Within t' n) :
    t'.Gap k := by
  obtain ⟨lost, gained⟩ := near
  obtain ⟨pos, gap⟩ :=
    worst (t.specialBroken - t'.specialBroken) (by omega) (t'.specialUnbroken - t.specialUnbroken) (by omega)
  dsimp only [worsen] at pos gap
  refine ⟨by omega, lt_of_le_of_lt ?generic (gap.trans_le ?special)⟩
  case generic => exact mul_le_mul_of_nonneg_left (share_le_share (by omega) (by omega)) k.cast_nonneg
  case special => exact share_le_share (by omega) (by omega)

end TwoByTwo

/-! ## The table of a way of counting -/

namespace Comparison

variable (c : Comparison) (S : Finset Design)

/-- All that a way of counting says about a design. -/
def verdict (d : Design) : Bool × Bool × Bool := (c.takesPart d, c.feature d, c.failed d)

/-- The number of designs that take part and have the given side and outcome. -/
def entry (feature failed : Bool) : ℕ := #{d ∈ S | c.verdict d = (true, feature, failed)}

def table : TwoByTwo := ⟨c.entry S true true, c.entry S true false, c.entry S false true, c.entry S false false⟩

theorem gap_of_table (h : (c.table S).Gap k) : c.Gap k S := by
  have entry_eq (b failed : Bool) : c.entry S b failed = #{d ∈ c.side S b | c.failed d = failed} := by
    simp only [entry, side, verdict, filter_filter, Prod.mk.injEq, and_assoc]
  have card_side (b : Bool) : #(c.side S b) = c.entry S b true + c.entry S b false := by
    simp only [entry_eq, ← Bool.not_eq_true, card_filter_add_card_filter_not]
  have rate_side (b : Bool) : rate c.failed (c.side S b) = share (c.entry S b true) (c.entry S b false) := by
    rw [rate, share, card_side, ← entry_eq]
  rw [Gap, ← card_pos, card_side, rate_side, rate_side]
  exact ⟨Nat.add_pos_right _ h.1, h.2⟩

theorem table_within (few : #(c.corrections S) ≤ n) : (mainCount.table S).Within (c.table S) n := by
  have changed (d) (hd : d ∈ S) (ne : c.verdict d ≠ mainCount.verdict d) : d ∈ c.corrections S :=
    mem_filter.2 ⟨hd, by simpa only [verdict, mainCount, ne_eq, Prod.mk.injEq, not_and_or] using ne⟩
  constructor <;> dsimp only [table, entry]
  case lost => exact (losses_le (fun d hd ne => changed d hd ne.symm) (by decide)).trans few
  -- What an entry gains by the corrections, it would lose if they were undone.
  case gained => exact (losses_le changed (by decide)).trans few

end Comparison

/-- The three steps, together with an example `bad` in which one more correction is too many. -/
theorem withstands {S : Finset Design} (bad : Comparison)
    (h : (∀ i ≤ n, ∀ j ≤ n, ((mainCount.table S).worsen n i j).Gap k) ∧ #(bad.corrections S) = n + 1 ∧ ¬ bad.Gap k S) :
    Withstands S k n :=
  ⟨fun c few => c.gap_of_table S (TwoByTwo.gap_of_worst h.1 (c.table_within S few)), bad, h.2⟩

/-! ## The two samples

In all four cases the bound is reached by the correction that hindsight would call for: a broken design that was graded special
becomes generic. The numbers 56, 191, 78 and 270 are the lines of the `(n + 1)`th such design in the sample. -/

/-- Call every broken design generic, up to the given line of the files. -/
def calledGenericUpTo (line : ℕ) : Comparison := { mainCount with feature d := d.special ∧ ¬ (d.broken ∧ d.line ≤ line) }

theorem room_for_error : RoomForError :=
  ⟨withstands (calledGenericUpTo 56) (by decide +kernel), withstands (calledGenericUpTo 191) (by decide +kernel),
    withstands (calledGenericUpTo 78) (by decide +kernel), withstands (calledGenericUpTo 270) (by decide +kernel)⟩

end BrokenDesigns
