import Authority.Main
import Acceptance.AcceptanceProofs.Takes
import Acceptance.AcceptanceProofs.LedgerBack
import Acceptance.AcceptanceProofs.Leaf
/-! The theorem. -/
namespace ByteValidator
theorem takes : Takes (mkZ theP) := takes_of ledBack (fun _ _ _ _ r u f y => have o := wal_ok r u f y
  ⟨o, fun _ _ => wal_paid (o.net.2.2.2.2.1.trans_lt (o.net.2.2.2.2.2.trans (by decide)))⟩) item_goes needs_of
theorem joined : Joined theZ := joined_of takes
end ByteValidator
#print axioms ByteValidator.joined
