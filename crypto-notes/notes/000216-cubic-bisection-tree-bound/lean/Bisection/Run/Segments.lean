import Bisection.Run.Final

/-! # The nine segments

The segment `i` leads from the state `52 + i` to the next one (see `Bisection.Rule.Segments`). -/

noncomputable section

namespace Bisection.Certificate

/-- The points `a₀`, `a₁` and `a₂` of a segment, in millionths, and the number of rounds that it takes. -/
structure Segment where
  (a₀ a₁ a₂ rounds : Nat)

def segment : Nat → Segment
  | 0 => ⟨166000, 619000, 1086000, 9⟩
  | 1 => ⟨181000, 638000, 1104000, 7⟩
  | 2 => ⟨244000, 713000, 1162000, 5⟩
  | 3 => ⟨169000, 624000, 1101000, 8⟩
  | 4 => ⟨138000, 590000, 1074000, 10⟩
  | 5 => ⟨147000, 605000, 1081000, 9⟩
  | 6 => ⟨94000, 549000, 1030000, 19⟩
  | 7 => ⟨79000, 540000, 1012600, 29⟩
  | _ => ⟨68000, 533000, 1000150, 90⟩

/-- The tails `T` are at least the point `t` of the segment `i`. -/
def passes (c : Bool) (T : List Table) (i t : Nat) : Bool := exceeds T (state c (52 + i)) (state c (52 + (i + 1))) t

/-- The mixed round of the segment `i`. -/
def checkMiddle (c : Bool) (i : Nat) : Bool :=
  passes c (nextTails c (state c (52 + i)) (state c (52 + (i + 1)))) i (segment i).a₁

/-- One round from the state `52 + i` serves both the segment that ends there and the one that starts there. -/
def checkCorner (c : Bool) (i : Nat) : Bool :=
  let T := nextTails c (state c (52 + i)) (state c (52 + i))
  (i == 0 || passes c T (i - 1) (segment (i - 1)).a₂) && (i == 9 || passes c T i (segment i).a₀)

end Bisection.Certificate
