import TowerOpeningStatements
/-! Levels of the four circuit shapes at the Johnson radius, one row per level; the last level of each shape sends its row in clear. -/
set_option maxRecDepth 100000
open scoped NNReal
namespace FoldTowerTests
def rowsJohnson : List Row := [
  /- Pool (6, 13, 55, 19) -/ ⟨192, 7, 22, 450560, 21504, 55, 19, 0, 0, 105762, 0, 25, 81, 56, 2, .count 7 34 393, 13400, 15955, 16594, 13400, 134⟩,
  /- Pool (4, 12, 35, 19) -/ ⟨192, 4, 15, 143360, 1344, 35, 19, 0, 0, 14701, 0, 81, 110, 36, 2, .count 9 98 3212, 13400, 15793, 16905, 13400, 134⟩,
  /- Pool (3, 12, 26, 17) -/ ⟨192, 3, 11, 106496, 168, 26, 17, 0, 0, 4707, 0, 110, 1, 27, 2, .count 5 138 6431, 13400, 15830, 19200, 13400, 134⟩,
  /- Seal (6, 17, 27, 22) -/ ⟨192, 6, 20, 3538944, 10688, 27, 22, 0, 0, 199599, 0, 331, 871, 28, 2, .count 20 373 46388, 13400, 14834, 16008, 13400, 134⟩,
  /- Seal (3, 16, 23, 18) -/ ⟨192, 3, 14, 1507328, 1336, 23, 18, 0, 0, 45706, 0, 871, 1039, 24, 2, .count 28 957 305700, 13400, 14640, 16257, 13400, 134⟩,
  /- Seal (3, 15, 19, 22) -/ ⟨192, 3, 11, 622592, 167, 19, 22, 0, 0, 10465, 0, 1039, 1, 20, 2, .count 18 1132 427876, 13400, 14785, 19200, 13400, 134⟩,
  /- Big (7, 12, 204, 18) -/ ⟨192, 7, 26, 835584, 327680, 204, 18, 0, 0, 563400, 0, 4, 25, 205, 2, .count 7 11 48, 13400, 16152, 16544, 13400, 134⟩,
  /- Big (5, 10, 81, 16) -/ ⟨192, 5, 19, 82944, 10240, 81, 16, 0, 0, 30217, 0, 25, 99, 82, 2, .count 14 41 568, 13400, 16030, 16643, 13400, 134⟩,
  /- Big (4, 9, 46, 16) -/ ⟨192, 4, 14, 23552, 640, 46, 16, 0, 0, 3980, 0, 99, 1, 47, 2, .count 20 124 5164, 13400, 15861, 19200, 13400, 134⟩,
  /- Mid (7, 11, 81, 17) -/ ⟨192, 7, 22, 165888, 20480, 81, 17, 0, 0, 60953, 0, 21, 99, 82, 2, .count 11 32 358, 13400, 16034, 16543, 13400, 134⟩,
  /- Mid (5, 10, 40, 16) -/ ⟨192, 5, 15, 40960, 640, 40, 16, 0, 0, 5301, 0, 99, 1, 41, 2, .count 14 116 4493, 13400, 15857, 19200, 13400, 134⟩]
theorem rowsJohnson_hold : rowsJohnson.length = 11 ∧ ∀ x ∈ rowsJohnson, x.Holds ∧ x.target = 134 ∧ x.gf = 0 :=
  ⟨rfl, fun x hx => ⟨Row.sound_nil (by decide +kernel) x hx, by revert x; decide +kernel⟩⟩
theorem front0 : Bits (25 * (2147483648 / 2 ^ 192)) 0 15635 :=
  bits_of (u := 25 * (2147483648 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
theorem front1 : Bits (331 * (2147483648 / 2 ^ 192)) 0 15262 :=
  bits_of (u := 331 * (2147483648 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
theorem front2 : Bits (4 * (549755822080 / 2 ^ 192)) 0 15099 :=
  bits_of (u := 4 * (549755822080 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
theorem front3 : Bits (21 * (2147483648 / 2 ^ 192)) 0 15660 :=
  bits_of (u := 21 * (2147483648 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
end FoldTowerTests
#print axioms FoldTowerTests.rowsJohnson_hold
#print axioms FoldTowerTests.front0
