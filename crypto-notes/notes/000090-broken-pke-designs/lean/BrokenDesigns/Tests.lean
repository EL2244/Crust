import BrokenDesigns.Definitions

/-!
# Tests of the records

These check the listed grades against the two reports and the outcomes against the kinds of attack, and look for empty cells.
-/

namespace BrokenDesigns

/-- All answers are on the scale from 1 to 5, and the grade worked out from them is the one that `designs.csv` lists. -/
theorem grades_as_listed : ∀ d ∈ designs, d.both (fun r => 1 ≤ r.grade ∧ r.grade ≤ 5) ∧ d.grade = d.listedGrade := by
  decide +kernel

/-- Every design is on exactly one side of the line. -/
theorem generic_eq_not_special (d : Design) : d.generic = !d.special := by
  rw [Design.generic, Design.special, ← decide_not, decide_eq_decide]
  omega

/-- Wherever the kind of attack is recorded, the outcome follows from it by the rules of Section 2. -/
theorem outcome_follows_attack :
    ∀ d ∈ designs, d.attack ≠ [] → d.outcome = if d.attack = [.«quasi-polynomial»] then .weakened else .broken := by
  decide +kernel

/-- Families, answers on a design's fate and years of attack are present wherever they should be. The other run has both
grades or neither. -/
theorem cells_filled :
    (∀ d ∈ proposals, d.family.isSome ∧ d.both (·.recallsFate ∈ [some .y, some .n])) ∧
    (∀ d ∈ designs, d.attackYear.isSome ↔ d.broken ∨ d.weakened) ∧
    (∀ d ∈ designs, d.first.otherGrade.isSome ↔ d.second.otherGrade.isSome) := by
  decide +kernel

end BrokenDesigns
