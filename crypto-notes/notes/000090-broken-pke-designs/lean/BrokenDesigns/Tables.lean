import BrokenDesigns.Statements

/-!
# The tables

The kernel works out all 72 cells from the records. The gap in every row is then read off the printed cells, as in the paper.
-/

open Finset

namespace BrokenDesigns

theorem table_1 : Table1 := by unfold Table1; decide +kernel

theorem table_2 : Table2 := by unfold Table2; decide +kernel

/-- In both halves of a printed row, the first fraction is more than `k` times the second. -/
def showsGap (k : ℕ) : List (ℕ × ℕ × ℤ) → Bool
  | [(a, m, _), (b, n, _), (a', m', _), (b', n', _)] =>
    (0 < n ∧ k * (b / n : ℚ) < a / m) ∧ (0 < n' ∧ k * (b' / n' : ℚ) < a' / m')
  | _ => false

theorem showsGap_row (c : Comparison) (k : ℕ) : showsGap k c.row ↔ c.Gap k submissions ∧ c.Gap k proposals := by
  simp only [Comparison.row, List.map_cons, List.map_nil, showsGap, decide_eq_true_eq, card_pos, Comparison.Gap, rate]

theorem gap_in_every_row : GapInEveryRow := by
  have printed : ∀ r ∈ table1, showsGap 2 r.2 := by decide +kernel
  intro r hr
  rw [← showsGap_row, table_1 r hr]
  exact printed r hr

/-- Not every feature shows a gap. Designs with a ring were broken no more often than the rest, in either sample. -/
theorem no_gap_for_rings :
    let c := { mainCount with feature d := d.has Report.ring }
    ¬ c.Gap 1 submissions ∧ ¬ c.Gap 1 proposals := by
  decide +kernel

end BrokenDesigns
