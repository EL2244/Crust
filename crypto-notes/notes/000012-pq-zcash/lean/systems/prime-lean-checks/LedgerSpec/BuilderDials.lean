import LedgerSpec.AllClaims
import LedgerSpec.BuilderHistory
/-! The claims for the history with builders, on the same notes and rules and for any routing function cls (no link, pruned node or joining). They hold at
any valid dials, with set tests by coins (X off, as in the variant) or exact. Liveness for old notes is conditional on room. The one run that meets the hypotheses is Met, at the toy dials. -/
namespace PrimeDesign
def Dial : Prop := Claims histBuilder
end PrimeDesign
