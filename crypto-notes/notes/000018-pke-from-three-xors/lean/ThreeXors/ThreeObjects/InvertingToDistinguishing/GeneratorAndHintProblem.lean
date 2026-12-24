import ThreeXors.ThreeObjects.HintProblem.GeneratorForLongLabels
import ThreeXors.ThreeObjects.HintProblem.HardnessAtFixedSizes
import ThreeXors.ThreeObjects.HintProblem.HardnessOfHiddenBits
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits
import ThreeXors.ThreeObjects.InvertingToDistinguishing.BalanceAndKeyTest
import ThreeXors.ThreeObjects.InvertingToDistinguishing.BiasOfKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CircuitForCandidateKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.GoldreichAsLocalGenerator
import ThreeXors.ThreeObjects.InvertingToDistinguishing.HypergraphsAsStrings
import ThreeXors.ThreeObjects.InvertingToDistinguishing.KeyFromVotes
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PolynomialAndSubexponentialHardness
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SearchToDecisionParameters
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SortingByPositions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SumsArePseudorandom

/-! # The function gives a generator and a hard hint problem

The reductions of Sections 15 and 16.1 are proved in separate files, each with the earlier ones as hypotheses. This file
puts them together, so that no hypothesis remains. The results are forms of Theorem 16.1 and of Corollaries 15.5(a) and
16.7. -/

open scoped Classical

namespace AnyPredicate

/-- A form of Theorem 16.1. Sort the samples by one position, make labels from them, amplify to one hard bit, and
lengthen the labels with the pseudorandom predicate. -/
theorem hint_hard_at_fixed_sizes : HintHardAtFixedSizes :=
  hint_problem_hard_at_fixed_sizes sorting_by_one_position (neighbors_give_labels bias_bounds) labels_give_hard_bit
    outputs_give_strong_generator pseudorandom_outputs_monotone

/-- Corollaries 15.5(a) and 16.7 for a balanced one-way predicate, from Theorems 15.3 and 16.1. -/
theorem one_way_gives_pseudorandom_and_hint : OneWayGivesPseudorandomAndHint :=
  pseudorandom_and_hint_of_reductions
    (one_way_gives_pseudorandom_sums
      (hidden_key_gives_pseudorandom_sums bias_bounds votes_recover_key candidate_has_small_circuit) sorting_by_blocks)
    sum_is_one_predicate hint_hard_at_fixed_sizes one_way_from_strings pseudorandom_to_strings balanced_from_counting

/-- Corollary 16.7 for a pseudorandom predicate, from Lemma 15.4(c) and Theorem 16.1. -/
theorem pseudorandom_gives_hint : PseudorandomGivesHint :=
  hint_of_reductions pseudorandom_gives_one_way hint_hard_at_fixed_sizes pseudorandom_from_strings

/-- A balanced one-way predicate gives the two assumptions of Theorem 11.3(a): a local generator and a hard hint
problem. -/
theorem one_way_gives_generator_and_hint : OneWayGivesGenerator :=
  generator_and_hint_of_pseudorandom one_way_gives_pseudorandom_and_hint goldreich_is_local_generator

end AnyPredicate
