import NikeParties.Sanity
import NikeParties.Triangle

/-! # All the statements are proved -/

namespace NikeParties

theorem noBlackBoxConstruction : NoBlackBoxConstruction := separation.noBlackBoxConstruction

example : Separation := separation
example : GeneralBound := generalBound
example : QueryAttack := queryAttack
example : AlmostEveryOracle := almostEveryOracle
example : SeparationWithRandomOracle := separationWithRandomOracle
example : NoBlackBoxConstructionWithRandomOracle := noBlackBoxConstructionWithRandomOracle
example : SeparationWithReuse := separationWithReuse
example : NoBlackBoxConstructionFromReusable := noBlackBoxConstructionFromReusable
example : Tightness := tightness
example : ExponentOptimal := exponentOptimal
example : Triangle := triangle

end NikeParties
