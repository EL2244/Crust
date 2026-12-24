import DenseCNF.Setting
import DenseCNF.Random
import DenseCNF.UpperBound
import DenseCNF.ConstantDensity
import DenseCNF.Lifting
import DenseCNF.ProofSearch
import DenseCNF.ProofSearch.Converse
/-!
# Every statement, with its proof

All the lower bounds but those for constant density go through the criterion, `Adversary.needsSize`: an adversary
whose answers have some entropy forces exponential size. `Expansion` builds such an adversary for random formulas, and
`Lifting` builds one for formulas on blocks. Constant density has an algebraic proof of its own.
-/
namespace DenseCNF

example : SoundAndComplete := sound_and_complete
example : GaussianElimination := gaussian_elimination
example : Unsatisfiable := unsatisfiable

example : RandomFormulas := random_formulas
example : NearlyQuadratic := nearly_quadratic
example : ConstantDensity := constant_density
example : UpperBound := upper_bound
example : EasyAtThreshold := easy_at_threshold

example : ExpandingFormulas := expanding_formulas
example : ExpandingRank := expanding_rank
example : ExpandingOnLinearSets := expanding_on_linear_sets

example : Lifting := lifting
example : SmallLifts := small_lifts
example : Pigeonhole := pigeonhole
example : NullstellensatzSeparation := nullstellensatz_separation

example : ProofSearch := proof_search
example : HardToApproximate := hard_to_approximate
example : NotAutomatable := not_automatable
example : AutomatableOtherwise := automatable_otherwise

end DenseCNF
