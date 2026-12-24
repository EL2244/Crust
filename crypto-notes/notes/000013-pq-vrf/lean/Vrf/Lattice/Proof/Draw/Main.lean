import Vrf.Lattice.Proof.Draw.Law
import Vrf.Lattice.Proof.Streams.Main
/-! # The draw of an attempt against the exact draw: theorems -/
namespace Vrf.Lattice.Draw.Main
theorem byWeight : ByWeight := Draw.byWeight
theorem sets : Sets := sets_of Streams.Main.coins Streams.Main.sets
end Vrf.Lattice.Draw.Main
