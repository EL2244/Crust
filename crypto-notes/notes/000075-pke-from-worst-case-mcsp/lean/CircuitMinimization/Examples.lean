import CircuitMinimization.Examples.Encryption
import CircuitMinimization.Examples.Learning
import CircuitMinimization.Examples.Lookups
import CircuitMinimization.Examples.Minimization
import CircuitMinimization.Examples.Steps
import CircuitMinimization.Examples.WeakPrf

/-! # Tests of the definitions

Nothing in the proof uses these theorems. They try the definitions on cases where the answer is known.

* Gap-MCSP is solved by exhaustive search (gap_solved_by_search). The two cases of its promise do not overlap (cases_are_disjoint). For
  δ < 1 both occur (both_cases_occur), and no circuit of size N/4 solves it (gap_needs_linear_size). For δ > 1 the assumption is false
  (not_hard_for_large_exponent).
* Memorizing is a learner (learnable_by_memorizing), and nothing learns from too few examples (not_learnable_from_few_examples).
  Arbitrary functions are hard to learn (learning_all_functions_is_hard).
* For δ < 1/2, a weak pseudorandom function in the library's sense is one in ours (weak_prf_of_usual). A random function is one, though
  not a small one (random_function_is_weak_prf). For δ > 1 there is none (no_weak_prf_for_large_exponent).
* There is a natural property against fewer than (n - 1)/2 gates (natural_property_against_few_gates), and none against all functions
  (no_natural_property_against_all_functions).
* A scheme that shows its message is not secure (not_secure_if_message_shows), nor is one that never decrypts
  (not_secure_if_nothing_decrypts).
* A short sum of single lookups does not cover the small circuits (LookupFormula.one_lookup_is_not_enough).
* Polynomial-time schemes exist (polyTimeScheme_exists), and at low levels so do pseudorandom labels and generators
  (labels_and_generators_exist). -/
