import Mathlib
import BrokenDesigns.Data

/-!
# The paper's definitions

The two samples, the line between generic and special designs, the kinds of trouble, and the statistics.
-/

open Finset

namespace BrokenDesigns

/-! ## The two samples -/

theorem records_nodup : records.Nodup :=
  have lines : records.map Design.line = List.range' 2 603 := by decide +kernel
  .of_map Design.line (lines ▸ List.nodup_range')

/-- All the records. As in the paper, a design that is in both samples, in two competitions or in two papers is counted in
each. -/
def designs : Finset Design := ⟨records, records_nodup⟩

/-- The three competitions. -/
def competitions : List Sample := [.«NIST 2017», .«Korea 2022», .«NIST 2023»]

/-- Their first-round submissions. -/
def submissions : Finset Design := {d ∈ designs | d.sample ≠ .ePrint}

/-- The schemes and assumptions proposed on ePrint. -/
def proposals : Finset Design := {d ∈ designs | d.sample = .ePrint}

namespace Design

variable (d : Design)

/-! ## Combining the two graders' answers -/

/-- The mean of the two answers to a numerical question. -/
def mean (answer : Report → ℕ) : ℚ := (answer d.first + answer d.second) / 2

/-- The grade of a design is the mean of the two answers, rounded up. -/
def grade : ℕ := ⌈d.mean Report.grade⌉₊

/-- Grades 1 to 3 are generic: the attacker faces an ordinary instance of a general problem. -/
def generic : Bool := d.grade ≤ 3

/-- Grades 4 and 5 are special: the instances have hidden structure, come with extra information or were invented for the
scheme. -/
def special : Bool := 4 ≤ d.grade

/-- The two answers fell on the same side of the line. -/
def sameSide : Bool := 4 ≤ d.first.grade ↔ 4 ≤ d.second.grade

/-- Special by the grades of the other run. A design that was not in that run keeps its grade. -/
def specialInOtherRun : Bool := 4 ≤ ⌈d.mean fun r => r.otherGrade.getD r.grade⌉₊

/-- A question counts as answered yes if one grader said yes and the other yes or unclear. -/
def has (question : Report → Answer) : Bool := (question d.first, question d.second) ∈ [(.y, .y), (.y, .u), (.u, .y)]

/-- Asked directly, the graders said that the key hides a special object or that extra information is published. -/
def trapdoorOrHint : Bool := d.has Report.trapdoor ∨ d.has Report.hint

/-- Both graders' reports have the property. -/
def both (P : Report → Bool) : Bool := P d.first ∧ P d.second

/-! ## The kinds of trouble -/

/-- Recorded as broken: an attack runs in polynomial time or is practical for a proposed parameter set, or a source reports a
break without giving its cost. -/
def broken : Bool := d.outcome = .broken

/-- Recorded as weakened: not broken, but a parameter set lost 30 bits or an attack runs in quasi-polynomial time. -/
def weakened : Bool := d.outcome = .weakened

/-- Broken, weakened or found to have a protocol flaw. -/
def hadTrouble : Bool := d.broken ∨ d.weakened ∨ d.flaw

/-- First broken in the given year. The year is that of the attack, even if its cost was estimated later. -/
def brokenIn (year : ℕ) : Bool := d.broken ∧ d.attackYear = some year

end Design

open Design

/-! ## Statistics -/

variable {α ι : Type}

/-- `count P S = (k, n)` says that `k` of the `n` members of `S` have the property `P`. -/
def count (P : α → Bool) (S : Finset α) : ℕ × ℕ := (#{x ∈ S | P x}, #S)

/-- The fraction of `S` that has the property, which is the probability that a uniformly random member has it. -/
def rate (P : α → Bool) (S : Finset α) : ℚ := #{x ∈ S | P x} / #S

/-- The rate, to the nearest percent. -/
def percent (P : α → Bool) (S : Finset α) : ℤ := round (100 * rate P S)

/-- How many times as often the special designs in `S` were broken as the generic ones. -/
def riskRatio (S : Finset Design) : ℚ := rate broken {d ∈ S | d.special} / rate broken {d ∈ S | d.generic}

/-- The Mantel–Haenszel risk ratio, which compares special and generic designs only within the same stratum `S i`. -/
def mantelHaenszel (I : Finset ι) (S : ι → Finset Design) : ℚ :=
  (∑ i ∈ I, (#{d ∈ S i | d.special ∧ d.broken} * #{d ∈ S i | d.generic} / #(S i) : ℚ)) /
  (∑ i ∈ I, (#{d ∈ S i | d.generic ∧ d.broken} * #{d ∈ S i | d.special} / #(S i) : ℚ))

/-! ## Ways of counting -/

/-- A way of counting splits the designs that take part by a feature, and compares how often the two sides failed. -/
structure Comparison where
  takesPart (d : Design) : Bool
  feature (d : Design) : Bool
  failed (d : Design) : Bool

/-- The paper's main count: of all designs, how often were the special ones broken, and how often the rest? -/
def mainCount : Comparison := { takesPart _ := true, feature := special, failed := broken }

namespace Comparison

variable (c : Comparison)

/-- The designs in `S` that take part and have the feature (`true`) or lack it (`false`). -/
def side (S : Finset Design) (b : Bool) : Finset Design := {d ∈ S | c.takesPart d ∧ c.feature d = b}

/-- In `S`, the designs with the feature failed more than `k` times as often as those without, of which there are some. -/
abbrev Gap (k : ℕ) (S : Finset Design) : Prop :=
  (c.side S false).Nonempty ∧ k * rate c.failed (c.side S false) < rate c.failed (c.side S true)

/-- A row of Table 1 or 2. It has cells for the submissions with and without the feature, and then for the proposals.
The cell `(37, 65, 57)` is printed as 37/65 (57%). -/
def row : List (ℕ × ℕ × ℤ) :=
  [c.side submissions true, c.side submissions false, c.side proposals true, c.side proposals false].map
    fun S => (#{d ∈ S | c.failed d}, #S, percent c.failed S)

end Comparison

end BrokenDesigns
