import Acceptance.AcceptanceProofs.MadeStrings
import Acceptance.AcceptanceProofs.GroundRounds
import Acceptance.AcceptanceProofs.DevicePress
import Acceptance.WalletRows.PaymentStatement
import Acceptance.AcceptanceProofs.JoinWords
import Authority.ApprovalTables.Validator
import Acceptance.WalletRows.WalletRows
import Acceptance.AcceptanceProofs.FillWitness
/-! The group's strings do not read stub or approval. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator
open SealProver Q.Goes
section
variable {x u : Stmt} (b : GS) (e : u.nx = x.nx ∧ u.g = x.g)
include e
theorem GS.c_eq : ∀ i, b.c u i = b.c x i := fun i => by induction i <;> simp only [GS.c, GS.ms, *]
theorem GS.sh_eq (i) : ∀ h, b.sh u i h = b.sh x i h := fun h => by induction h <;> simp only [GS.sh, b.c_eq e, *]
end
theorem aw_eq (T : Tables) (x : Stmt) (a b n) : T.aw T.pre n (x.fill a b).cut = T.aw T.pre n x := rfl
theorem gs_eq (T : Tables) (x : Stmt) (a b) : gs T (x.fill a b).cut = gs T x := by unfold gs msg Phi; simp only [aw_eq]
end ByteValidator
