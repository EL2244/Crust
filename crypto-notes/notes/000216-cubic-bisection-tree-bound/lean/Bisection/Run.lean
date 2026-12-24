import Bisection.Certificate.Soundness
import Bisection.Run.BlueRounds
import Bisection.Run.BlueSegments
import Bisection.Run.Numbers
import Bisection.Run.RedRounds
import Bisection.Run.RedSegments

/-! # The result of the computation (7.11)

The kernel's checks lead from the empty state through 52 single rounds and along nine segments to the final state, from
which the probabilities of the colors are read off. -/

open MeasureTheory

namespace Bisection.Certificate

/-- The single rounds. -/
theorem reaches_round (c : Bool) : ∀ n ≤ 52, Reaches c n (state c n)
  | 0, _ => reaches_zero c _
  | n + 1, early => by
    have check : checkRound c n := by cases c; exacts [blue_rounds n early, red_rounds n early]
    have before := reaches_round c n (by omega)
    simp only [checkRound, state] at check before ⊢
    exact before.next check

/-- The round in which the segment `i` starts. -/
def startOf : ℕ → ℕ
  | 0 => 52
  | i + 1 => startOf i + (segment i).rounds

theorem segment_arrives : ∀ i < 9, let s := segment i
    Nat.repeat (advance s.a₀ s.a₁ s.a₂) s.rounds 0 = 1000000 ∧ s.a₀ ≤ 2000000 ∧ s.a₁ ≤ 2000000 ∧ s.a₂ ≤ 2000000 := by
  decide +kernel

/-- The segments. -/
theorem reaches_corner (c : Bool) : ∀ i ≤ 9, Reaches c (startOf i) (state c (52 + i))
  | 0, _ => reaches_round c 52 le_rfl
  | i + 1, hi => by
    have corners : ∀ i < 10, checkCorner c i := by cases c; exacts [blue_corners, red_corners]
    have mixed : checkMiddle c i := by cases c; exacts [blue_middles i hi, red_middles i hi]
    have first := corners i (by omega)
    have last := corners (i + 1) (by omega)
    have before := reaches_corner c i (by omega)
    simp only [checkCorner, checkMiddle, passes, state, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Nat.add_sub_cancel] at first mixed last before ⊢
    exact before.segment (first.2.resolve_left (by omega)) mixed (last.1.resolve_left (by omega))
      (segment_arrives i hi).1 (segment_arrives i hi).2

theorem reaches_earlierState (c : Bool) : Reaches c 200 (earlierState c) :=
  (reaches_corner c 8 (by decide)).mono (by decide)

theorem reaches_finalState (c : Bool) : Reaches c 240 (finalState c) :=
  (reaches_corner c 9 le_rfl).mono (by decide)

/-- What a result of the last step says about the colors. -/
theorem probability_of_lastStep {c : Bool} {F : Bool → Bool → Bool} {n : ℕ} {tables : Stored}
    (checked : tables = lastTables c (finalState c)) (result : n ≤ lastBound c tables F)
    (mono : IsIncreasing F := by decide) : κ ^ 2 * (n / 10 ^ 7) ≤ (gaussians Site).real
      {Z | F (coloring (idealLabels Z) 241 root = c) (coloring (idealLabels Z) 241 root' = c)} := by
  have scale {total : ℕ} (h : total = lastStepFrom c (finalState c) tables F) : (n / 10 ^ 7 : ℝ) ≤ total / 2 ^ 80 := by
    rw [lastBound, ← h] at result
    have : (n * 2 ^ 80 : ℝ) ≤ 10 ^ 7 * total := mod_cast (by clear h; omega : n * 2 ^ 80 ≤ 10 ^ 7 * total)
    linarith
  exact (mul_le_mul_of_nonneg_left (scale (by rw [checked, ← lastStep_eq])) (sq_nonneg κ)).trans
    ((reaches_finalState c).lastStep_le le_rfl mono)

/-- A vertex is red, or is blue, with these probabilities at least. -/
theorem one_end : ∀ c : Bool, (if c then 0.5000007 else 0.4999976) ≤
    (gaussians Site).real {Z | coloring (idealLabels Z) 241 root = c}
  | true => le_trans (by norm_num [κ]) ((probability_of_lastStep redLast_eq one_red).trans_eq (by simp))
  | false => le_trans (by norm_num [κ]) ((probability_of_lastStep blueLast_eq one_blue).trans_eq (by simp))

/-- Both ends of an edge are red, or both are blue, with these probabilities at least. -/
theorem both_ends : ∀ c : Bool, (if c then 0.4599418 else 0.4599386) ≤
    (gaussians Site).real {Z | coloring (idealLabels Z) 241 root = c ∧ coloring (idealLabels Z) 241 root' = c}
  | true => le_trans (by norm_num [κ]) ((probability_of_lastStep redLast_eq both_red).trans_eq (by simp))
  | false => le_trans (by norm_num [κ]) ((probability_of_lastStep blueLast_eq both_blue).trans_eq (by simp))

end Bisection.Certificate
