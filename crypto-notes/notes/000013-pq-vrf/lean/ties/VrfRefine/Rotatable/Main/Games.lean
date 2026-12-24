import VrfRefine.Rotatable.Main
import VrfRefine.Rotatable.Proof.Joined
import VrfRefine.Rotatable.Proof.Games.Hide
import VrfRefine.Rotatable.Proof.Games.Stalls
import VrfRefine.Rotatable.Proof.Privacy.Top
/-! # The crate on SHAKE, and in the games -/
namespace VrfRefine.Rotatable
open Vrf.Transparency.Bytes Play
theorem joined : Joined := joined_of verifies refuses audits evaluates proves rotates stops total values
theorem complete : ForAll Complete := fun cap g X long c h => complete_of keysExact (builds long) (verifies cap g X long c h)
  (audits cap g X long c h) (evaluates cap g X long c h) (proves cap g X long c h) (rotates cap g X long c h)
theorem honest : ForAll Correct := fun cap g X long c h =>
  correct_of (verifies cap g X long c h) (evaluates cap g X long c h) (complete cap g X long c h)
theorem knows : InRom Knows := knows_of theorem1 counts isCrate verifies audits
theorem unique : InRom Unique := unique_of theorem1 counts isCrate builds verifies audits
theorem apart : InRom Apart := apart_of theorem1 counts isCrate builds verifies audits
theorem moves : InRom Moves := moves_of theorem1 counts isCrate builds verifies audits
theorem games : Games := ⟨⟨served, builds, lab_injective⟩, ⟨complete, honest, complete.onShake, honest.onShake, seldom_all, figure⟩,
  knows, unique, apart, moves⟩
theorem hidden : InRom Hidden := hidden_of conceals evaluates proves rotates
theorem privacy : InRom Private := private_of theorem2 verifies evaluates proves rotates
end VrfRefine.Rotatable
