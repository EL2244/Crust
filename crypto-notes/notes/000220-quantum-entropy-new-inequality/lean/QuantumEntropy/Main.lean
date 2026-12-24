import QuantumEntropy.CopyLemma
import QuantumEntropy.Remarks
import QuantumEntropy.Pippenger.ThreeSystems

/-!
# Every statement, with its proof

The heart of the argument is `exists_secondSample`, and within it `Setting.exists_threeProperties`.
-/

namespace QuantumEntropy

example : StatesAreBasic := states_are_basic
example : InequalityHolds := inequality_holds
example : InequalityIsIndependent := inequality_is_independent
example : BasicInequalitiesAreIncomplete := basic_inequalities_are_incomplete
example : ConesDiffer := cones_differ
example : ViolationWithoutPenalty := violation_without_penalty
example : PenaltyDominates := penalty_dominates
example : ApproximateCopyLemma := approximate_copy_lemma
example : QuantumConeIsConvexCone := quantum_cone_is_convex_cone
example : ConesAgree := cones_agree
example : ClassicalCopiesHaveNoPenalty := classical_copies_have_no_penalty
example : SharedClassicalValues := shared_classical_values
example : ClassicalZhangYeung := classical_zhang_yeung
example : NoSecondSampleOfEntanglement := no_second_sample_of_entanglement

end QuantumEntropy
