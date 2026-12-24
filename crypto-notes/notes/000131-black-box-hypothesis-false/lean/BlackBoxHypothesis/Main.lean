import BlackBoxHypothesis.Statements
import BlackBoxHypothesis.Companion
import BlackBoxHypothesis.Discrepancy
import BlackBoxHypothesis.ExponentialHardness
import BlackBoxHypothesis.FewQueries
import BlackBoxHypothesis.Hard
import BlackBoxHypothesis.ImpagliazzoWigderson
import BlackBoxHypothesis.Satisfiability

/-!
# The black-box hypothesis is false

One-way functions give a family `F` of unobfuscatable functions, and derandomization gives the tests `A`. The counterexample is
`F.property A`: some key matches the function, and begins with 1. It is easy from a circuit, and hard from an oracle.
-/

namespace BlackBoxHypothesis

open Complexity Statements DiscrepancySets

theorem main_theorem : MainTheorem := fun oneWay hard => by
  obtain ⟨F, hides⟩ := exists_family .uniform oneWay
  obtain ⟨A, explicit⟩ := exists_explicit_discrepancySets hard
  exact ⟨circuitsWith (F.property A), isSemantic_circuitsWith _, F.mem_P A explicit, F.not_hasBlackBoxAlgorithm A hides⟩

theorem hypothesis_is_false : HypothesisIsFalse := fun oneWay hard hypothesis => by
  obtain ⟨L, semantic, easy, noAlgorithm⟩ := main_theorem oneWay hard
  exact noAlgorithm (hypothesis L semantic (P_subset_BPP easy))

theorem nonuniform_theorem : NonuniformTheorem := fun oneWay => by
  obtain ⟨F, hides⟩ := exists_family .nonuniform oneWay
  obtain ⟨A⟩ := nonempty_discrepancySets
  exact ⟨circuitsWith (F.property A), isSemantic_circuitsWith _, F.mem_PPoly A, F.not_hasBlackBoxAlgorithmWithAdvice A hides⟩

theorem np_is_then_hard : NPIsThenHard := not_NP_subset_PPoly

theorem false_if_exponentially_hard : FalseIfExponentiallyHard := fun hard =>
  hypothesis_is_false (oneWayFunctionsExist_of_circuits hard.oneWayFunctionExists) hard.eRequiresExponentialCircuits

theorem satisfiability_is_then_hard : SatisfiabilityIsThenHard := fun hard => hard.satisfiability_hard

theorem false_if_satisfiability_is_easy : FalseIfSatisfiabilityIsEasy :=
  ⟨isSemantic_circuitSAT, not_hasBlackBoxAlgorithm_circuitSAT, fun hypothesis =>
    ⟨hypothesis.not_NP_subset_BPP, hypothesis.P_ne_NP⟩⟩

theorem only_time_is_saved : OnlyTimeIsSaved := fun oneWay hard => by
  obtain ⟨F, hides⟩ := exists_family .uniform oneWay
  obtain ⟨A, explicit⟩ := exists_explicit_discrepancySets hard
  have few := F.decidableInFewQueries A explicit
  exact ⟨F.property A, F.mem_P A explicit, F.not_hasBlackBoxAlgorithm A hides, few, few.sensitivity_le⟩

theorem discrepancy_sets_exist : DiscrepancySetsExist := nonempty_discrepancySets

theorem explicit_discrepancy_sets : ExplicitDiscrepancySets := exists_explicit_discrepancySets

theorem rising_thresholds : RisingThresholds := fun _ _ _ pos =>
  ⟨mem_nearlyZero_of_eq_zero pos, acceptance_le_of_mem_nearlyZero, fun _ => mem_nearlyZero_iff⟩

theorem tests_can_be_run : TestsCanBeRun := fun _ explicit => explicit.exists_algorithm

end BlackBoxHypothesis
