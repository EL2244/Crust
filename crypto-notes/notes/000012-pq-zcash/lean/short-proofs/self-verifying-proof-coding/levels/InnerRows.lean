import TowerOpeningStatements
/-! Levels of the history and service proofs at the Johnson radius. -/
set_option maxRecDepth 100000
open scoped NNReal
namespace FoldTowerTests
def rowsHistory : List Row := [
  /- history (7, 16, 56, 19) -/ ⟨192, 7, 24, 3670016, 106496, 56, 19, 8, 0, 648773, 0, 66, 102, 57, 2, .count 14 85 2416, 15900, 16093, 16296, 15900, 159⟩,
  /- history (4, 16, 36, 16) -/ ⟨192, 4, 17, 2359296, 8192, 36, 16, 8, 0, 150323, 0, 102, 279, 37, 2, .count 7 127 5401, 15900, 16156, 16375, 15900, 159⟩,
  /- history (4, 16, 25, 17) -/ ⟨192, 4, 13, 1638400, 512, 25, 17, 8, 0, 31958, 0, 279, 1, 26, 2, .count 5 311 32330, 15900, 16003, 19200, 15900, 159⟩]
theorem rowsHistory_hold : rowsHistory.length = 3 ∧ ∀ x ∈ rowsHistory, x.Holds ∧ x.target = 159 ∧ x.gf = 8 :=
  ⟨rfl, fun x hx => ⟨Row.sound_nil (by decide +kernel) x hx, by revert x; decide +kernel⟩⟩
theorem firstHistory : Bits (66 * (12582912 / 2 ^ 192)) 0 15900 :=
  bits_of (u := 66 * (12582912 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
theorem ringHistory : Bits (66 * (2147483648 / 2 ^ 192)) 8 15900 :=
  bits_of (u := 66 * (2147483648 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
def rowsService : List Row := [
  /- service (7, 15, 45, 20) -/ ⟨192, 7, 22, 1474560, 30720, 45, 20, 0, 0, 221742, 0, 72, 342, 46, 2, .count 12 86 2501, 14300, 15445, 16126, 14300, 143⟩,
  /- service (4, 14, 32, 16) -/ ⟨192, 4, 15, 524288, 2048, 32, 16, 0, 0, 33486, 0, 342, 308, 33, 2, .count 24 392 51247, 14300, 15068, 16547, 14300, 143⟩,
  /- service (4, 13, 24, 18) -/ ⟨192, 4, 11, 196608, 128, 24, 18, 0, 0, 5318, 0, 308, 1, 25, 2, .count 8 334 37284, 14300, 15419, 19200, 14300, 143⟩]
theorem rowsService_hold : rowsService.length = 3 ∧ ∀ x ∈ rowsService, x.Holds ∧ x.target = 143 ∧ x.gf = 0 :=
  ⟨rfl, fun x hx => ⟨Row.sound_nil (by decide +kernel) x hx, by revert x; decide +kernel⟩⟩
theorem firstService : Bits (72 * (6291456 / 2 ^ 192)) 0 14300 :=
  bits_of (u := 72 * (6291456 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
theorem ringService : Bits (72 * (2147483648 / 2 ^ 192)) 0 14300 :=
  bits_of (u := 72 * (2147483648 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))
end FoldTowerTests
#print axioms FoldTowerTests.rowsHistory_hold
#print axioms FoldTowerTests.rowsService_hold
#print axioms FoldTowerTests.ringHistory
#print axioms FoldTowerTests.ringService
