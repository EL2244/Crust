import Vrf.Select.Main
import Vrf.Select.Witness.Chains
/-! # The controls for selection and chains, in one list -/
namespace Vrf.Select.Witness
open Common Function Vrf.Qrom
/-- Distinct points, a set that is fixed before the points and the order of the links are each needed. The counts bind,
and the bound for four digests is below 1 at the work 2^120. -/
theorem selectClaim : Variant Injective False ∧ ¬ Variant (fun _ => True) False ∧ ¬ Variant Injective True ∧ ¬ Unordered ∧
    ¬ Player all all 0 0 0 (.ask (.inl true) .ret : Prog (Bool ⊕ Empty) (Two (fun _ => Bool) fun _ => Unit) Bool) ∧
    chainBound (2 ^ 120) (1 / 2 ^ 128) (2 ^ 256) 4 ≤ 1 / 2 ^ 7 :=
  ⟨variant_holds tuplesAfter, not_repeated, not_following, not_unordered, counts_bind tuplesAfter, numbers⟩
end Vrf.Select.Witness
