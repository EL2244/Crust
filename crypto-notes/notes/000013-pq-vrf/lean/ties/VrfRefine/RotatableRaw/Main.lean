import VrfRefine.RotatableRaw.Proof.Games
import VrfRefine.RotatableRaw.Proof.Seldom
import VrfRefine.RotatableRaw.Proof.Hidden
import VrfRefine.Rotatable.Main.Games
/-! # The games of rotatable-vrf with oracles on strings: top theorems -/
namespace VrfRefine.RotatableRaw
open Vrf.Transparency.Bytes Rotatable Rotatable.Play
theorem on_strings : Turns := turns
theorem code_knows : OnStrings Knows := knows served verifies audits Rotatable.knows counts
theorem code_unique : OnStrings Unique := unique served verifies audits Rotatable.knows builds Rotatable.unique
theorem code_apart : OnStrings Apart := apart served verifies audits Rotatable.knows builds Rotatable.apart
theorem code_moves : OnStrings Moves := moves served verifies audits Rotatable.knows builds Rotatable.moves
theorem code_hides : OnStrings Hidden := RotatableRaw.hidden served evaluates proves rotates Rotatable.hidden
theorem stalls_seldom : Seldom := seldom seldom_all
end VrfRefine.RotatableRaw
