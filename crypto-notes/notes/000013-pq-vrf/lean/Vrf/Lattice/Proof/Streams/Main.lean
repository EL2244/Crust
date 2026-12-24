import Vrf.Lattice.Proof.Streams.Plant
import Vrf.Lattice.Proof.Streams.Weight
import Vrf.Lattice.Proof.Streams.Prefix
/-! # The laws of the draws of SPEC.md section 2: theorems -/
namespace Vrf.Lattice.Streams.Main
theorem words : Words := Streams.words
theorem rare : Rare := rare_of words
theorem weight : Weight := weight_of words
theorem prefixes : Prefix := prefix_fill
theorem plant : Plant := Streams.plant
theorem sets : Sets := sets_of rare
theorem key : Key := key_of weight sets
theorem coins : Coins := coins_of words
end Vrf.Lattice.Streams.Main
