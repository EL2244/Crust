import ConcreteGap.Extraction.Code.Check

/-!
# The code with 256 positions

It holds 221 bits in 353 gates. Long formulas save gates, so six of its formulas have seven leaves, one more than the paper's
Definition 8.1 allows. They have fifteen relations, and the collisions that result cost at most 0.03 bits of a block.

The paper's code has twenty formulas of six leaves, and about the same cost. It has 64 relations, too many for the
kernel to count its collisions.
-/

namespace ConcreteGap
open AndTree

/-- The base code for `r = 8`. -/
def code8 : BaseCode where
  r := 8
  ands := 110
  sums := [
    (3, 7), (1, 3), (2, 0), (6, 2), (4, 6), (7, 0), (4, 13), (5, 11), (9, 15), (1, 12)]
  formulas := [
    twoCombs [11, 12, 16, 14, 8] [1, 13], twoCombs [1, 16, 6, 3, 0] [4, 7], twoCombs [17, 15, 11, 7, 3] [10, 13],
    twoCombs [10, 9, 16, 17, 2] [8, 4], twoCombs [14, 2, 1, 12, 9] [0, 5], twoCombs [15, 1, 11, 8, 14] [2, 16],
    twoCombs [6, 14, 17, 3, 10] [15], twoCombs [6, 9, 7, 10, 2] [14], twoCombs [13, 12, 3, 17, 8] [5],
    twoCombs [7, 2, 3, 10, 15] [12], twoCombs [0, 11, 4, 8, 1] [16], twoCombs [9, 5, 15, 6, 13] [8],
    twoCombs [16, 12, 17] [13, 8], twoCombs [14, 10, 9] [3, 12], twoCombs [0, 12, 2] [5, 3],
    twoCombs [8, 0, 10] [17, 14], twoCombs [14, 0, 8] [16, 1], twoCombs [15, 13, 4] [5, 1],
    twoCombs [16, 17, 9] [11, 10], twoCombs [5, 7, 2] [9, 17], twoCombs [13, 16, 5] [10, 3],
    twoCombs [7, 11, 17] [15, 12], twoCombs [7, 14, 10] [12, 6]]

/-- Fifteen relations, as many as there are pairs of long formulas. -/
def code8Relations : List BaseCode.Relation := [
  (23, [2, 20, 21, 23]), (33, [4, 6, 8, 10, 14, 16, 22, 28, 30, 32, 33]), (34, [14, 16, 22, 30, 34]),
  (40, [2, 4, 8, 10, 11, 38, 40]), (45, [2, 14, 18, 21, 38, 45]), (47, [2, 6, 11, 14, 16, 22, 28, 35, 38, 42, 47]),
  (56, [6, 11, 14, 18, 20, 21, 28, 35, 38, 46, 50, 52, 54, 56]),
  (57, [6, 11, 14, 18, 20, 21, 30, 32, 38, 46, 52, 57]), (58, [9, 14, 16, 22, 30, 32, 38, 46, 58]),
  (59, [2, 16, 18, 20, 21, 22, 52, 59]), (62, [4, 11, 62]),
  (68, [2, 4, 9, 11, 16, 18, 20, 21, 22, 26, 32, 35, 42, 44, 50, 52, 54, 68]),
  (69, [2, 6, 11, 14, 16, 22, 28, 35, 42, 44, 64, 66, 69]), (70, [21, 22, 66, 70]),
  (71, [2, 6, 11, 26, 28, 30, 42, 44, 66, 71])]

/-- Its codewords differ in degree at most 6, and it loses at most 0.03 bits of a block. -/
theorem code8_isGood : code8.IsGood 2 (3 / 100) := BaseCode.isGood_of_passes code8Relations (by decide +kernel)

/-- The counts quoted at the top of this file. -/
theorem code8_numbers : code8.blockLength = 221 ∧ code8.gates = 353 ∧ code8.sums.length = 10 := by decide +kernel

end ConcreteGap
