import TowerOpeningStatements
/-! Levels of a shorter seal shape at the Johnson radius, one row per level; the last level sends its row in clear. -/
set_option maxRecDepth 100000
open scoped NNReal
namespace FoldTowerTests
def rowsSeal : List Row := [
  /- Seal 2 (6, 17, 27, 22) -/ ⟨192, 6, 20, 3538944, 10688, 27, 22, 0, 0, 199599, 0, 331, 478, 28, 2, .count 20 373 46388, 13400, 14834, 16181, 13400, 134⟩,
  /- Seal 2 (3, 18, 19, 23) -/ ⟨192, 3, 14, 4980736, 1336, 19, 23, 0, 0, 86825, 0, 478, 1039, 20, 2, .count 8 519 89853, 13400, 14827, 16257, 13400, 134⟩,
  /- Seal 2 (3, 15, 19, 22) -/ ⟨192, 3, 11, 622592, 167, 19, 22, 0, 0, 10465, 0, 1039, 1, 20, 2, .count 18 1132 427876, 13400, 14785, 19200, 13400, 134⟩]
theorem rowsSeal_hold : rowsSeal.length = 3 ∧ ∀ x ∈ rowsSeal, x.Holds ∧ x.target = 134 ∧ x.gf = 0 :=
  ⟨rfl, fun x hx => ⟨Row.sound_nil (by decide +kernel) x hx, by revert x; decide +kernel⟩⟩
theorem frontSeal : Bits (331 * (2147483648 / 2 ^ 192)) 0 15262 :=
  bits_of (u := 331 * (2147483648 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
end FoldTowerTests
#print axioms FoldTowerTests.rowsSeal_hold
#print axioms FoldTowerTests.frontSeal
