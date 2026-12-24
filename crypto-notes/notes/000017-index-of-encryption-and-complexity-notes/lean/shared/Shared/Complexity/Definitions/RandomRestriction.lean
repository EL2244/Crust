import Shared.Complexity.Definitions.DecisionTree
import Shared.Probability.Definitions

/-! # Random restrictions -/

noncomputable section

namespace Complexity

/-- What a random restriction does to one variable: it is free with probability `p`, and otherwise a fair coin. -/
def restrictionCell (p : ℝ) : Law (Option Bool) :=
  (coin p).bind fun free => (unif Bool).map fun b => if free then none else some b

/-- The random restriction that leaves each variable free with probability `p` and fixes the others to fair coins,
all independently. -/
def randomRestriction (ι : Type) [Finite ι] (p : ℝ) : Law (Restriction ι) := Law.pi fun _ => restrictionCell p

end Complexity
