import Vrf.Transparency.Proof.Even
import Vrf.Transparency.Proof.Block
/-! # One generation -/
namespace Vrf.Transparency
theorem fresh_alternating : Alternating.Fresh := Alternating.fresh
theorem fresh_block : Block.Fresh := Block.fresh
theorem fresh_anchored : Anchored.Fresh := Anchored.fresh
end Vrf.Transparency
