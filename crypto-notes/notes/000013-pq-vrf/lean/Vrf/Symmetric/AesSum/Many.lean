import Vrf.Symmetric.AesSum.Main
import Vrf.Symmetric.AesSum.Proof.ManyTop
/-! # The quantum bound for many users -/
namespace Vrf.Symmetric.AesSum
theorem manyUsers : ManyUsers ∧ ManyUsers128 ∧ TellersLift :=
  have h := manyUsers_of (Select.tuples_of (Select.tuplesAfter_of Select.coreTuples)); ⟨h.1, h.2, tellersLift⟩
end Vrf.Symmetric.AesSum
