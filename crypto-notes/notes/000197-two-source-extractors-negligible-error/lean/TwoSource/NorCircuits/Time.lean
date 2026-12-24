import TwoSource.NorCircuits.FanIn
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.MoreNumbers

/-!
# The fan-ins are found in polynomial time

The search tries `P²` values, and compares two powers in binary for each.
-/

noncomputable section

namespace TwoSource

open Complexity

variable {α : Type*} {e : α → Tree} {P b : α → ℕ}

theorem ptime_largestFanIn (hP : PTime e P) (hb : PTime e b) : PTime e fun a => largestFanIn (P a) (b a) :=
  PTime.findGreatest (p := fun a w => P a ^ w ≤ b a * (P a - 1) ^ w) (hP.powConst 2) <|
    PDec.leBinary (hP.weaken.btime.powNat .var) (hb.weaken.btime.mulNat (hP.pred.weaken.btime.powNat .var))

@[ptime] theorem ptime_fanIn (hP : PTime e P) : PTime e fun a => fanIn (P a) := ptime_largestFanIn hP hP

@[ptime] theorem ptime_rootFanIn (hP : PTime e P) : PTime e fun a => rootFanIn (P a) :=
  (ptime_largestFanIn hP (.const 2)).succ

end TwoSource
