import Vrf.Qrom.Keyed
import Vrf.Qrom.Proof.Modes.Numbers
import Vrf.Qrom.Proof.Modes.Select
import Vrf.Qrom.Witness.ModesNeeds
/-! # The Ascon and AES modes -/
namespace Vrf.Qrom.Modes
theorem main : Claim := have d := densities Keyed.inGames select
  ⟨select, counts, finders Keyed.inGames, d, ascon_secure d, aes_secure d⟩
theorem witnesses : Witness.Claim := Witness.claim
theorem needs : Witness.Needs := Witness.needs
end Vrf.Qrom.Modes
