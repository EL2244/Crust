import OneQuantumParty.Separation.Theorem
import OneQuantumParty.Examples.CubicLowerBound
import OneQuantumParty.Examples.Machines
import OneQuantumParty.Examples.Probabilities

/-!
# The results

The attack is proved for any oracle that is derived from a random table. Here the parties query the table itself. The
other two statements are `black_box_separation` in `Separation/Theorem.lean` and `cubic_lower_bound` in
`Examples/CubicLowerBound.lean`.
-/

namespace OneQuantumParty

theorem attackConstant_eq : (attackConstant : ℝ) = 10 ^ 13 := by
  rw [attackConstant]
  norm_num

theorem main_theorem : MainTheorem := by
  unfold MainTheorem
  intros
  rw [← attackConstant_eq]
  apply Protocol.broken _ .direct <;> assumption

theorem any_range : AnyRange := by
  unfold AnyRange
  intros
  rw [← attackConstant_eq]
  apply Protocol.broken_any_range _ .direct <;> assumption

theorem has_normal_form : HasNormalForm := by
  unfold HasNormalForm
  intros
  exact QuantumProtocol.exists_normalForm _ ‹_›

theorem classical_queries : ClassicalQueries := by
  unfold ClassicalQueries
  intros
  rw [← attackConstant_eq]
  apply QuantumProtocol.broken_of_queries_le _ .direct <;> assumption

theorem classical_queries_any_range : ClassicalQueriesAnyRange := by
  intro X Y M K _ _ _ _ _ _ _ P n δ hn few classical hδ hδ1
  rw [← attackConstant_eq]
  exact P.broken_of_normalForm .direct few classical fun P' few' => P'.broken_any_range .direct hn few' hδ hδ1

theorem any_timing : AnyTiming := by
  unfold AnyTiming
  intros
  rw [← attackConstant_eq]
  apply QuantumProtocol.broken _ .direct <;> assumption

end OneQuantumParty
