import Vrf.Hash.Bias.Proof.Trees
import Vrf.Math.Database.Main
/-! # The bounds on bias hold -/
namespace Vrf.Hash.Bias
theorem main : Claim :=
  have a := anyKey Database.pricedClaim
  have l := lateBound Database.pricedClaim
  ⟨a, l, ofPaths a l, chainTree (ofPaths a l), table (ofPaths a l)⟩
end Vrf.Hash.Bias
