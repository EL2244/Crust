import TwoSource.Condenser.Analysis
import TwoSource.Condenser.Components

/-!
# The condenser (Section 11)

The condenser holds `s ^ 3` elections, each a tree of NOR gates, and outputs their results.

* `Elections` defines the trees for any components, and `Guarantees` lists what the analysis needs from these.
* `BadLabels` shows that there are few ways for a subtree to be bad. So every vote and every bad subtree has a short
  name, and `Family` builds from them one small family of events that serves every second input.
* `Voters` shows that the good voters are almost independent. `Circuit` cuts the trees off at the bad labels, and
  `Admissible` checks that Theorem 8.2 applies to what is left.
* `Analysis` concludes that the elections are fair and simple.
* `Parameters` and `Components` supply components with the guarantees. The names stay short only if the trees are
  shallow, and `Condenser/Threshold` works out the min-entropy that this takes.
* `Evaluation` evaluates the trees a layer at a time, and `Time` concludes that the condenser runs in polynomial time.

The paper fixes the fan-in `W` and then looks for the probability `p` of a vote. Here `p` is a power of two and `W` is
chosen to suit it, so that a voter only has to compare two strings.
-/

noncomputable section

namespace TwoSource

open Condenser

variable {n n' s : ℕ}

/-- The function 2Cond: the results of the elections in which the voters read `x` and the roots have the label `y`. -/
def condenser (s : ℕ) (x : BitString n) (y : BitString n') : BitString (s ^ 3) :=
  (elections s n n').result (s ^ 3) x (rootLabel _ (ratio s ^ levels s n') y)

/-- **Proposition 7.5.** Above the threshold, the condenser is fair and simple on any `s` sources of min-entropy
`s ^ c₂`. -/
theorem isSimpleCondenser_condenser (hs : Large s) (hn : n ≤ 2 ^ s) (above : threshold C₂ n' ≤ s) (below : s ≤ n') :
    IsSimpleCondenser (condenser s : BitString n → BitString n' → _) s (s ^ c₂) :=
  have shallow := shallow_of_threshold hs above below
  (shallow.guarantees hn).isSimpleCondenser rootLabel_injective (length_rootLabel shallow.input_le)

end TwoSource
