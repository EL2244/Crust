import Bisection.Background.Acyclic
import Bisection.Clusters
import Bisection.Rule
import Bisection.Sanity
import Bisection.Transfer.SimpleGraphs
import Bisection.Wave

/-! # The tree is the worst case: bisecting cubic graphs

Any local rule for the tree gives a bisection of every large cubic graph (`Transfer.lean`). Two simple rules are
analyzed by hand (`Wave.lean`), and the min-sum rule by computer (`Rule.lean`). The min-sum rule also leaves many stars
and pairs (`Clusters.lean`). -/

namespace Bisection

/-- **Proposition 7.1.** -/
theorem good_rule_exists : GoodRuleExists := ⟨minSumRule (2 ^ 18) 241, isGoodRule_minSumRule⟩

/-- **Theorem 1.1.** This is Theorem 6.4 for a good rule: `3ν/2 + ε ≤ 0.12019`, and the error term is at most
`N / 2 ^ 17`. -/
theorem small_bisections : SmallBisections := good_rule_exists.smallBisections

theorem small_bisections_of_simple_graphs : SmallBisectionsOfSimpleGraphs := small_bisections.simpleGraphs

/-- **Proposition A.1.** -/
theorem stars_and_pairs : StarsAndPairs :=
  exists_selection_minSumRule.elim fun Selected properties => ⟨_, Selected, isGoodRule_minSumRule, properties⟩

end Bisection
