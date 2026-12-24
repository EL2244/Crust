import Shared.Quantum.Queries.Basic

/-! # Checks on the model

One query reads one value of the oracle, and without a query nothing can be learned about it. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {X Y Q Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Q] [DecidableEq Q]

/-- The algorithm that asks for the value at `x` and outputs it. -/
@[reducible] def QueryAlgorithm.read (x : X) : QueryAlgorithm (X × Y) Y where
  Work := Unit
  queries := 1
  start := tensor (ket (x, 0)) (ket ())
  start_isState := (isState_ket _).tensor (isState_ket _)
  step _ := 1
  step_isUnitary _ := isUnitary_one
  output z := z.1.2

theorem QueryAlgorithm.prob_read (x : X) (H : X → Y) (E : Y → Prop) [Decidable (E (H x))] :
    (QueryAlgorithm.read x).prob (standardOracle H) E = if E (H x) then 1 else 0 := by
  have : (QueryAlgorithm.read x).state (standardOracle H) 1 = ket ((x, H x), ()) := by
    rw [QueryAlgorithm.state_succ, QueryAlgorithm.state_zero]
    simp only [one_mulVec, kronecker_mulVec_tensor, standardOracle, basisMap_mulVec_ket, zero_add]
    exact tensor_ket _ _
  exact (congrArg (outcomeProb · _) this).trans (outcomeProb_ket ((x, H x), ()) fun z => E z.1.2)

/-- Without a query, the output does not depend on the oracle. -/
theorem QueryAlgorithm.prob_eq_of_no_queries (A : QueryAlgorithm Q Out) (h : A.queries = 0) (O O' : Op Q) :
    A.prob O = A.prob O' := by
  ext E; simp [QueryAlgorithm.prob, h]

end Shared.Quantum
