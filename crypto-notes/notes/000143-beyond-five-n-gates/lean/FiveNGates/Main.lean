import Bisection.Main
import FiveNGates.FromRules

/-!
# The theorems that use the best rule

Propositions 7.4 and 9.5 are Propositions 7.1 and A.1 of note 000216 on cubic graphs, whose project proves them as
`good_rule_exists` and `stars_and_pairs`.
-/

namespace FiveNGates

/-- The plain cut reaches `5.16 n`. -/
theorem by_computer : ByComputer := by_computer_of_rule Bisection.good_rule_exists

/-- **Theorem 5.2.** -/
theorem small_circuits_decompose : SmallCircuitsDecompose := small_circuits_decompose_of_rule Bisection.stars_and_pairs

/-- **Theorem 1.1.** -/
theorem extractors_need_many_gates : ExtractorsNeedManyGates := small_circuits_decompose.extractorsNeedManyGates

theorem extractor_languages_are_hard : ExtractorLanguagesAreHard := small_circuits_decompose.extractorLanguagesAreHard

theorem hard_language_in_P : HardLanguageInP := extractor_languages_are_hard.hardLanguageInP

end FiveNGates
