import MonotoneMatching.LowerBound
import MonotoneMatching.Consequences.Clique
import MonotoneMatching.Consequences.ExplicitFunction
import MonotoneMatching.Consequences.LiftingTheorem
import MonotoneMatching.Consequences.Negations
import MonotoneMatching.Consequences.SimplerQuestions
import MonotoneMatching.Consequences.UpperBounds
import MonotoneMatching.Removal.Counting
import MonotoneMatching.Sanity.Circuits
import MonotoneMatching.Sanity.Existence
import MonotoneMatching.Sanity.Lifting
import MonotoneMatching.Sanity.SpanPrograms
import MonotoneMatching.Sanity.Surplus
import Shared.Probability.Entropy.Shearer

/-!
# Monotone circuits for perfect matching need size `2 ^ Ω(n)`

Each statement of `MonotoneMatching.Statements`, with the theorem that proves it.
-/

namespace MonotoneMatching

example : MatchingLowerBound := matching_lower_bound
example : DegreeThreeLowerBound := degree_three_lower_bound
example : SeparationLowerBound := separation_lower_bound
example : MatchingUpperBound := matching_upper_bound
example : MatchingWithNegations := matching_with_negations
example : ExplicitFunction := explicit_function
example : EveryMonotoneFunction := every_monotone_function
example : CliqueComplexity := clique_complexity
example : SimplerQuestionsAreEasy := simpler_questions_are_easy
example : SimplerQuestionsLowerBound := simpler_questions_lower_bound
example : LiftingTheorem := lifting_theorem

end MonotoneMatching
