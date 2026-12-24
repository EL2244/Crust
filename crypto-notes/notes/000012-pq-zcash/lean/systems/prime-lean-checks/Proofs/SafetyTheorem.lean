import Proofs.AuthTheorem
import Proofs.SupplyNamedNotes
import Proofs.OneOpening
import Proofs.BundlePage
/-! The theorem. -/
namespace PrimeDesign
theorem safe {hist : Cfg → Hist} (h1 : ∀ c, c.Ok → HistOK c (hist c)) : Safe hist :=
  safe_of h1 (fun c => step_ok c _) (fun c _ => funds_ok c) (fun c _ => AuthorityProofs.kept_ok c) fun c _ => AuthorityProofs.auth_ok c
end PrimeDesign
#print axioms PrimeDesign.safe
