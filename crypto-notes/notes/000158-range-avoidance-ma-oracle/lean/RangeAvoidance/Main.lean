import RangeAvoidance.MainTheorem
import RangeAvoidance.HardLanguage
import RangeAvoidance.Power
import RangeAvoidance.BlackBox
import RangeAvoidance.Smart
import RangeAvoidance.Smart.Solutions
import RangeAvoidance.SomeSolution
import RangeAvoidance.Sanity

/-!
# Range avoidance with a Merlin–Arthur oracle

Every statement of `Statements.lean`, with the theorem that proves it.
-/

namespace RangeAvoidance

example : MainTheorem := main_theorem
example : HardLanguage := hard_language

example : SamePower := same_power
example : OneReduction := one_reduction
example : WithoutCoins := without_coins
example : CompleteLanguage := complete_language

example : Relativizes := relativizes
example : OneMachine := one_machine
example : HardLanguageRelativizes := hard_language_relativizes
example : BlackBox := black_box

example : BorderlineNeeded := borderline_needed
example : NoSmartAlgorithm := no_smart_algorithm
example : NoSmartMachine := no_smart_machine
example : OracleAgainstSmartAccess := oracle_against_smart_access
example : SmartBoundDoesNotRelativize := smart_bound_does_not_relativize

example : SomeSolution := some_solution

end RangeAvoidance
