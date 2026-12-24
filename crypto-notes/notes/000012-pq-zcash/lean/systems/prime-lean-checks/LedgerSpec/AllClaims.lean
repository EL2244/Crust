import LedgerSpec.IdealModel
import LedgerSpec.SyncStale
import LedgerSpec.NonEmptyClauses
import LedgerSpec.Witnesses
/-! All claims on the design, but the default device's screen and finding, and the link to circuits. Each part states its limits. -/
namespace PrimeDesign
def Claims (hist : Cfg → Hist) : Prop := Safe hist ∧ Live hist ∧ Met .toy hist ∧ Widest hist ∧ Rare hist ∧ Joined hist ∧ Synced hist ∧ NfOnly hist ∧
  Unblocked hist ∧ Keys hist ∧ Calm hist ∧ Dated hist ∧ Coined hist ∧ Free hist ∧ Starts hist ∧ Forgets hist ∧ Ready hist ∧ Stays hist
def Main : Prop := Claims histFile ∧ Witnessed ∧ PrunedValidator.Pruned ∧ PrunedValidator.Joins ∧ PrunedValidator.Stands ∧ Owned ∧ CoinsEmpty ∧ CoinsStep ∧
  Constants ∧ Record ∧ Again ∧ One ∧ Fixes ∧ Sweeps ∧ Heard ∧ Looks ∧ Total ∧ Scarce ∧ Shorts ∧ Fair ∧ Spends ∧ Undo ∧
  Cfg.real.Ok ∧ Cfg.toy.Ok ∧ (∀ c l R x, x ≠ .allOnes 256 → (histFile c).room l R x) ∧ Shows ∧ Words ∧ Ids ∧ Surplus
end PrimeDesign
