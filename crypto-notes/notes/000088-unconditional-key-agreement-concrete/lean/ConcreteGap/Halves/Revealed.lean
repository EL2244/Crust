import ConcreteGap.Halves.BoxGraph
import ConcreteGap.Halves.Votes

/-!
# What a turn reveals

A turn reveals the inputs of the waiting half, one bit for each link that has crossed to it, and `0.667` bits for each
gate of the working half in the interval. We write this number as its value for a perfectly even coloring, plus the size of
the cut, plus two linear functions of the colors. The first does not depend on the interval, and the second has few terms
if the interval is late.
-/

noncomputable section
namespace ConcreteGap.BoxGraph
open Finset Classical

variable {V E : Type} (G : BoxGraph V E)

/-- The indicator of the boxes from the time `τ` on. -/
def isLate (τ : ℕ) (v : V) : ℕ := if τ ≤ G.time v then 1 else 0

/-- The `g` gates of a box have one color, and so they contribute `g²` to a variance. This is at most `g` plus its bulk. -/
def bulk (v : V) : ℕ := 3 * G.inputs v + 20 * G.redundancy v

/-- The coefficient of a color in the part that depends on the interval. -/
def lateWeight (a b d : ℕ) (v : V) : ℝ :=
  G.flow b v / 2 - 0.38 * G.isLate d v * (G.inputs v + 0.07 * G.bulk v) - 0.667 * (G.isLate a v - G.isLate b v) * G.gates v

variable [Fintype V]

/-- The inputs that are unread at the time `τ`, with a surcharge for bulk. We claim credit for 38% of this number. -/
def unread (τ : ℕ) : ℝ := G.after G.inputs τ + 0.07 * G.after G.bulk τ

/-- The gates of one color from the time `τ` on. -/
def work (color : V → Bool) (side : Bool) : ℕ → ℝ := G.after fun v => if color v = side then G.gates v else 0

/-- The bits revealed when the boxes of the color `side` work from the time `a` to `b`, and the next interval ends at `d`.
A fraction `δ` of the inputs is given away in any case. -/
def revealed (δ : ℝ) (color : V → Bool) (side : Bool) (a b d : ℕ) : ℝ :=
  (1 - δ) * (∑ v with color v ≠ side ∧ G.time v < d, G.inputs v : ℕ) +
    #{e ∈ G.links | G.time (G.head e) < b ∧ color (G.tail e) = side ∧ color (G.head e) ≠ side} +
    0.667 * (G.work color side a - G.work color side b)

theorem sum_isLate_mul (f : V → ℕ) (τ : ℕ) : ∑ v, (G.isLate τ v * f v : ℝ) = G.after f τ :=
  sum_congr rfl fun v _ => by simp [isLate]

theorem unread_nonneg (τ : ℕ) : 0 ≤ G.unread τ := by
  unfold unread
  linarith [G.after_nonneg G.inputs τ, G.after_nonneg G.bulk τ]

theorem two_mul_work (color : V → Bool) (side : Bool) (τ : ℕ) :
    2 * G.work color side τ = G.after G.gates τ + colorSign side * ∑ v, G.isLate τ v * G.gates v * colorSign (color v) := by
  simp only [work, ← sum_isLate_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by cases color v <;> cases side <;> simp [colorSign] <;> ring

/-- Stopping earlier saves at least the gates that are left out. -/
theorem revealed_add_le {δ : ℝ} (hδ : δ ≤ 1) (color : V → Bool) (side : Bool) (a : ℕ) {b b' d d' : ℕ}
    (hb : b' ≤ b) (hd : d' ≤ d) :
    G.revealed δ color side a b' d' + 0.667 * (G.work color side b' - G.work color side b) ≤ G.revealed δ color side a b d := by
  have inputs : ∑ v with color v ≠ side ∧ G.time v < d', G.inputs v ≤ ∑ v with color v ≠ side ∧ G.time v < d, G.inputs v :=
    sum_le_sum_of_subset fun _ => by grind
  have links : #{e ∈ G.links | G.time (G.head e) < b' ∧ color (G.tail e) = side ∧ color (G.head e) ≠ side} ≤
      #{e ∈ G.links | G.time (G.head e) < b ∧ color (G.tail e) = side ∧ color (G.head e) ≠ side} :=
    card_le_card fun _ => by grind
  rw [← Nat.cast_le (α := ℝ)] at inputs links
  unfold revealed
  linarith [mul_le_mul_of_nonneg_left inputs (sub_nonneg.2 hδ)]

variable {G} in
/-- The decomposition. A cut link leaves the working half or enters it, and the difference of the two counts is a flow. -/
theorem Valid.two_mul_revealed_le (valid : G.Valid) {δ : ℝ} (hδ : δ ≤ 1 / 20) (color : V → Bool) (side : Bool) (a b d : ℕ) :
    2 * G.revealed δ color side a b d ≤
      (1 - δ) * G.after G.inputs 0 - 0.38 * G.unread d + 0.667 * (G.after G.gates a - G.after G.gates b) +
        #{e ∈ G.links | G.time (G.head e) < b ∧ color (G.tail e) ≠ color (G.head e)} -
        colorSign side * ∑ v, ((1 - δ) * G.inputs v - G.flow 0 v / 2) * colorSign (color v) -
        colorSign side * ∑ v, G.lateWeight a b d v * colorSign (color v) := by
  obtain ⟨s, hs⟩ : ∃ s : V → ℝ, ∀ v, s v = colorSign side * colorSign (color v) / 2 := ⟨_, fun _ => rfl⟩
  have links : 2 * (#{e ∈ G.links | G.time (G.head e) < b ∧ color (G.tail e) = side ∧ color (G.head e) ≠ side} : ℝ) ≤
      #{e ∈ G.links | G.time (G.head e) < b ∧ color (G.tail e) ≠ color (G.head e)} +
        (∑ v, G.flow 0 v * s v - ∑ v, G.flow b v * s v) := by
    rw [sum_flow_mul, sum_flow_mul, natCast_card_filter, natCast_card_filter, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    simp only [hs, ← not_le]
    by_cases late : b ≤ G.time (G.head e) <;> cases color (G.tail e) <;> cases color (G.head e) <;> cases side <;>
      norm_num [late, colorSign]
  have boxes : 2 * ((1 - δ) * (∑ v with color v ≠ side ∧ G.time v < d, G.inputs v : ℕ) +
        0.667 * (G.work color side a - G.work color side b)) + (∑ v, G.flow 0 v * s v - ∑ v, G.flow b v * s v) ≤
      (1 - δ) * G.after G.inputs 0 - 0.38 * G.unread d + 0.667 * (G.after G.gates a - G.after G.gates b) -
        colorSign side * ∑ v, ((1 - δ) * G.inputs v - G.flow 0 v / 2) * colorSign (color v) -
        colorSign side * ∑ v, G.lateWeight a b d v * colorSign (color v) := by
    simp only [unread, work, ← sum_isLate_mul, sum_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have claim : (G.bulk v : ℝ) ≤ 21 * G.inputs v := by
      have := valid.isBox v
      exact_mod_cast (by unfold IsBox bulk redundancy capacity at *; split_ifs <;> omega : G.bulk v ≤ 21 * G.inputs v)
    have inputs : (0 : ℝ) ≤ G.inputs v := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hδ inputs
    simp only [hs, lateWeight, ← not_le, show G.isLate 0 v = 1 from ite_eq_left (Nat.zero_le _), isLate.eq_def G d]
    by_cases hd : d ≤ G.time v <;> cases color v <;> cases side <;>
      simp only [hd, colorSign, ne_eq, reduceCtorEq, not_true, not_false_eq_true, and_true, and_false, ite_true, ite_false,
        Nat.cast_zero, Nat.cast_one] <;> linarith only [this, claim, inputs]
  unfold revealed
  linarith

end ConcreteGap.BoxGraph
