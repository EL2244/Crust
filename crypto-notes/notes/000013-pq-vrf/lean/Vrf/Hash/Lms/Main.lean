import Vrf.Hash.Lms.Proof.Secret
import Vrf.Hash.Lms.Proof.Bytes
import Vrf.Hash.Lms.Proof.Standard
/-! # The VRF inside LMS: the theorems -/
namespace Vrf.Hash.Lms
theorem main : Correct ∧ Encoded ∧ Extract ∧ Unique ∧ Unbiased ∧ Secret := ⟨correct, encoded, extract_holds, unique, unbiased, secret⟩
theorem standard : Signs ∧ Verifies ∧ Exhausts ∧ Stock := ⟨signs, verifies, exhausts, stock_eq⟩
end Vrf.Hash.Lms
