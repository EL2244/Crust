import Vrf.Symmetric.Sets.Witness.Crate
import Vrf.Symmetric.Sets.Witness.Pins
import Vrf.Symmetric.Sets.Witness.Prove
import Vrf.Symmetric.Sets.Witness.Shown
/-! # Several parameter sets in one game (designs/d-symmetric/proofs.md, sections 9 and 11) -/
namespace Vrf.Symmetric.Sets.Main
theorem setsHide : SetsHide := Sets.setsHide
theorem allSecret : Coded.AllSecret := Coded.allSecret
theorem allFigure : Coded.AllFigure := Coded.allFigure
theorem allBridge : Coded.AllBridge := Coded.allBridge
theorem sameKeys : Coded.SameKeys := Coded.sameKeys
theorem premises : Coded.Premises := Coded.premises
theorem proves : Coded.Proves := Coded.proves
theorem shown : Shown := Sets.shown_loses
theorem pins : Pins := Sets.pins
end Vrf.Symmetric.Sets.Main
