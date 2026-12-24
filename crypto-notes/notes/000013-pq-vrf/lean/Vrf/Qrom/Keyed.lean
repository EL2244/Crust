import Vrf.Qrom.Proof.Keyed.Batch
import Vrf.Qrom.Proof.Keyed.Glue
import Vrf.Qrom.Witness.Keyed
/-! # Keyed calls -/
namespace Vrf.Qrom.Keyed
theorem inGames : InGames := played_of_core core
theorem split : Split := within_of_played inGames.1
theorem rounds : Rounds := within_of_played inGames.2
end Vrf.Qrom.Keyed
