/-! # Labels, messages and colors (Section 7.1)

The finite part of the rule, which the proofs and the computation share. -/

namespace Bisection

/-- What the field says about a vertex. The paper writes -2, -1, 1 and 2. -/
inductive Label
  | pinnedBlue
  | blue
  | red
  | pinnedRed
  deriving DecidableEq

/-- The message that a vertex sends on, given its label and the messages `a` and `b` from its other two neighbors: how
much its branch would save if the edge were red rather than blue. It lies between -5 and 5. -/
def Ψ : Label → Int → Int → Int
  | .pinnedBlue, _, _ => -5
  | .blue, a, b => min (max a 0 + max b 0) 5 - min (1 + max (-a) 0 + max (-b) 0) 5
  | .red, a, b => min (1 + max a 0 + max b 0) 5 - min (max (-a) 0 + max (-b) 0) 5
  | .pinnedRed, _, _ => 5

/-- The color of a vertex, given its label and the three messages that enter it. An edge is red if the two messages
along it have a positive sum, and an unpinned vertex follows the majority of its edges. -/
def colorOf : Label → Int → Int → Int → Bool
  | .pinnedBlue, _, _, _ => false
  | .pinnedRed, _, _, _ => true
  | l, a, b, c => 2 ≤ [a + Ψ l b c, b + Ψ l a c, c + Ψ l a b].countP (0 < ·)

/-- A message as the color `c` sees it. -/
def seenBy (c : Bool) (m : Int) : Int := if c then m else -m

/-- The label as the color `c` sees it: for `c` blue, the two colors are exchanged. -/
def Label.seenBy : Label → Bool → Label
  | l, true => l
  | pinnedBlue, false => pinnedRed
  | blue, false => red
  | red, false => blue
  | pinnedRed, false => pinnedBlue

end Bisection
