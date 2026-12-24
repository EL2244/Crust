import Vrf.Hash.Signed.Proof.Raid
import Vrf.Hash.Signed.Proof.Life
/-! # The lottery beside clocked signing keys: the theorems -/
namespace Vrf.Hash.Signed
theorem side : Absorbs := absorbs
theorem lottery : Priced ∧ Beside ∧ Page := ⟨priced, beside, page⟩
theorem corruption : Raided ∧ RaidedPage := ⟨raids, raidsPage⟩
theorem lifelong : LifePriced ∧ LifeBeside ∧ LifePage := ⟨lifePriced, lifeBeside, lifePage⟩
end Vrf.Hash.Signed
