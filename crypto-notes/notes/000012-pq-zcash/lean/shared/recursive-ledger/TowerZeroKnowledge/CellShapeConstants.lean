import TowerZeroKnowledge.ClosedZkTheorems
open TowerProofs TowerProofs.CellTableRel
set_option exponentiation.threshold 6000
/-- cells at C = 4 with the virtual slot and one child: one of 2,552 blocks and 34 words, one of 2,720 blocks and 28 words; two V cells of 2,448 blocks; a V cell of 2,512 blocks -/
theorem shp4 : (nlOK (25 * 2 ^ 11) (8 * (39 * 2 ^ 1) + 4 + 16) 82 (179 + 1) 1880 25 13 ∧ hzOK 1 12 32 82 39 25 ∧ 16 * 82 + 179 + 127 ≤ 2048) ∧
    (nlOK (25 * 2 ^ 11) (8 * (36 * 2 ^ 1) + 4 + 16) 87 (186 + 1) 1985 25 15 ∧ hzOK 1 12 32 87 36 25 ∧ 16 * 87 + 186 + 127 ≤ 2048) ∧
    (nlOK (25 * 2 ^ 11) (8 * (39 * 2 ^ 1) + 4 + 16) 79 (170 + 1) 1877 25 13 ∧ hzOK 1 12 32 79 39 25 ∧ 16 * 79 + 170 + 127 ≤ 2048) ∧
    nlOK (25 * 2 ^ 11) (8 * (39 * 2 ^ 1) + 4 + 16) 81 (176 + 1) 1878 25 13 ∧ hzOK 1 12 32 81 39 25 ∧ 16 * 81 + 176 + 127 ≤ 2048 := by
  simp only [nlOK, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
#print axioms shp4
