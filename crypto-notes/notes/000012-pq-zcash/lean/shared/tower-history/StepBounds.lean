import LedgerRules.FactorDepth
/-! The bound on the factoring of sums, for this folder's text of the history verifier. -/
namespace StepBounds
open CompiledCircuits
theorem factor_tower {n} (l : 9 ≤ n) (v T) : HiddenChild.prts v n T = HiddenChild.prts v 20 T := (factor_texts l).1 v T
#print axioms factor_tower
end StepBounds
