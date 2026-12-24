import Shared.Cryptography.Definitions.Attackers

/-!
# The puzzle, with ideal boxes (Section 2)

There is a box at every node of the binary tree of depth `d`. It holds a share, and its combination is the sum of the shares in
the two boxes below it. This file is all that the two halves of the proof have in common. One half makes boxes whose root nobody
can open, and the other turns any boxes into a line.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography

variable {d : ℕ}

/-- The paper's `Open`. It takes the address of a box and a guess at its combination, and returns a bit that says whether the box
opened, together with what was inside. -/
abbrev Boxes (d : ℕ) : Type := List F2 → Str d → F2 × Str d

/-- The combination of the box at `p`, as in (8.1). The leaves have the combination 0. -/
def combination (share : List F2 → Str d) (p : List F2) : Str d :=
  if p.length < d then share (p ++ [0]) + share (p ++ [1]) else 0

/-- Each box gives up its share for its combination, and nothing for any other guess. -/
def Boxes.Hold (boxes : Boxes d) (share : List F2 → Str d) : Prop :=
  ∀ p w, p.length ≤ d → boxes p w = if w = combination share p then (1, share p) else 0

end NashFromLpn
