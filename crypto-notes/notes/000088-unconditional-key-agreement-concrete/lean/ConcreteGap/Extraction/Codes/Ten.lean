import ConcreteGap.Extraction.Code.Check

/-!
# The code with 1024 positions

This is the paper's code. It holds 835 bits in 1323 gates, and is injective.
-/

namespace ConcreteGap
open AndTree

/-- The base code for `r = 10`. -/
def code10 : BaseCode where
  r := 10
  ands := 417
  sums := [
    (3, 9), (2, 6), (1, 7), (5, 8), (13, 4), (0, 11), (10, 14), (4, 7), (6, 12), (16, 0), (8, 19), (3, 18), (2, 15),
    (22, 19), (8, 18), (13, 11), (18, 23)]
  formulas := [
    twoCombs [15, 12, 18, 4, 19, 11, 5] [17], twoCombs [19, 12, 10, 8, 6, 4, 9] [2],
    twoCombs [7, 1, 9, 0, 13, 19, 4] [11], twoCombs [21, 20, 5, 7, 6, 17, 19] [16],
    twoCombs [19, 9, 6, 11, 17, 15, 14] [5], twoCombs [21, 3, 5, 12, 13, 2, 17] [20],
    twoCombs [9, 5, 12, 21, 2, 14, 17] [7], twoCombs [10, 16, 19, 7, 8, 11, 21] [12],
    twoCombs [11, 3, 12, 2, 13, 7, 5] [0], twoCombs [1, 15, 20, 6, 8, 16, 4] [9],
    twoCombs [4, 3, 17, 9, 18, 20] [11, 5], twoCombs [15, 1, 4, 12, 14, 20] [6, 21],
    twoCombs [3, 21, 11, 2, 20, 4] [16, 17], twoCombs [3, 16, 15, 9, 12, 8] [17, 6],
    twoCombs [24, 26, 10, 22, 7, 3] [25, 11], twoCombs [16, 12, 11, 15, 4] [7, 13],
    twoCombs [0, 17, 6, 5, 8] [1, 15], twoCombs [15, 6, 8, 16, 18] [1, 10], twoCombs [24, 4, 11, 1, 10] [23, 22],
    twoCombs [16, 0, 8, 4, 12] [23, 7], twoCombs [16, 15, 4, 2, 24] [26, 3], twoCombs [2, 0, 20, 4, 12] [5, 24],
    twoCombs [19, 2, 10, 21, 20] [9, 25], twoCombs [9, 24, 23, 4, 8] [5, 16], twoCombs [9, 8, 1, 15, 11] [10, 20],
    twoCombs [25, 11, 21, 16, 26] [2, 7], twoCombs [12, 11, 9, 21, 4] [6, 22], twoCombs [0, 12, 11, 5, 10] [17, 24],
    twoCombs [22, 20, 1, 10, 9] [26, 6], twoCombs [19, 9, 7, 2, 3] [22, 25], twoCombs [7, 21, 25, 14, 16] [8, 23],
    twoCombs [14, 3, 26, 2, 15] [12, 17], twoCombs [20, 15, 25, 11, 12] [14, 9], twoCombs [0, 14, 24, 19, 3] [2, 6],
    twoCombs [17, 5, 14, 23, 15] [16, 19], twoCombs [13, 1, 24, 2] [21, 17, 9], twoCombs [8, 22, 0, 1] [24, 11, 9],
    twoCombs [2, 3, 12, 14] [20, 17, 25], twoCombs [9, 21, 22, 4] [12, 25, 17], twoCombs [17, 25, 9, 4] [20, 0, 24],
    twoCombs [7, 20, 21, 3] [11, 19, 5], twoCombs [21, 26, 15, 17] [8, 16, 5], twoCombs [19, 20, 10] [4, 9, 22],
    twoCombs [9, 24, 13] [10, 15, 18], twoCombs [18, 16, 24] [11, 6, 5], twoCombs [17, 4, 24] [25, 21, 20],
    twoCombs [17, 5, 12] [25, 20, 22], twoCombs [1, 4, 20] [13, 17, 24], twoCombs [20, 3, 12] [6, 13, 4],
    twoCombs [5, 9, 3] [6, 8, 26], twoCombs [17, 2, 21] [7, 24, 8], twoCombs [0, 7, 11] [5, 4, 26],
    twoCombs [0, 18, 26] [24, 11, 17], twoCombs [0, 14, 11] [3, 13, 2], twoCombs [4, 14, 25] [15, 10, 20],
    twoCombs [9, 14, 24] [8, 19, 4], twoCombs [24, 7, 0] [11, 13, 1], twoCombs [20, 25, 14] [1, 3, 23],
    twoCombs [21, 18, 0] [14, 23, 11], twoCombs [10, 8, 1] [26, 25, 17], twoCombs [6, 16, 12] [4, 5, 22],
    twoCombs [4, 19, 11] [18, 2, 24], twoCombs [8, 17, 22] [3, 14, 11], twoCombs [2, 18, 12] [21, 13, 17],
    twoCombs [12, 7, 9] [17, 2, 19], twoCombs [1, 19, 6] [21, 16, 11], twoCombs [4, 12, 7] [22, 9, 14],
    twoCombs [4, 26, 6] [7, 9, 21], twoCombs [11, 16, 7] [15, 17, 9], twoCombs [7, 17, 3] [6, 15, 10],
    twoCombs [25, 1, 14] [26, 6, 17], twoCombs [7, 6, 20] [24, 3, 15]]

/-- Its codewords differ in degree at most 7, and it loses nothing. -/
theorem code10_isGood : code10.IsGood 3 0 := BaseCode.isGood_of_passes [] (by decide +kernel)

/-- The counts quoted at the top of this file. -/
theorem code10_numbers : code10.blockLength = 835 ∧ code10.gates = 1323 ∧ code10.sums.length = 17 := by decide +kernel

end ConcreteGap
