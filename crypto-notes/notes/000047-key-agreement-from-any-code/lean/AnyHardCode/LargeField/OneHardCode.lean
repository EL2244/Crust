import AnyHardCode.LargeField.Babai
import AnyHardCode.LargeField.EveryCode

/-! # One hard code

Corollary 6.2(a): we give the reduction Babai's circuits for graph isomorphism. -/

namespace AnyHardCode

/-- **Corollary 6.2(a),** for the protocol of the main theorem. -/
theorem one_hard_code : Statements.OneHardCode := by
  obtain ⟨P, uniform, error, reduction, -⟩ := every_code
  refine ⟨P, uniform, error, fun babai => ?_⟩
  obtain ⟨C, easy⟩ := reduction.circuitReduction
  obtain ⟨C', absorbs⟩ := babai.exists_exponent 1 C
  refine ⟨C', fun s x T hard S η broken => lt_of_not_ge fun large => ?_⟩
  obtain ⟨G, graphs, bound⟩ := absorbs s
  refine easy s x S G η broken graphs fun f size circuit solves => ?_
  simpa using ((bound S η).trans large).trans_lt (hard f size circuit solves)

end AnyHardCode
