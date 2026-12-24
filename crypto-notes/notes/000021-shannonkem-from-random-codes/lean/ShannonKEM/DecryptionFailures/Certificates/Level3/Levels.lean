import ShannonKEM.DecryptionFailures.OneBlock.Computation
import ShannonKEM.DecryptionFailures.NotNearest.SharperComputation
/-! The constants of the two polynomials, and the counts of near codewords that all ranges share. -/
namespace ShannonKEM.Slots.Level3
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def firstLevel : Level := ⟨8, 4, 27, 2, 84, 279, 261, 2, 5, [[15, 12, 12, 12, 9, 9, 9], [14, 12, 12, 8, 8], [10, 9, 8], [6]]⟩

def secondLevel : Level := ⟨16, 11, 43, 16845, 0, 672, 274, 2, 7, [[21, 18, 18, 15, 15, 15, 12, 12, 12, 9, 9, 6, 6, 6, 6, 3, 3, 3, 3, 3, 3], [20, 17, 16, 14, 12, 11, 10, 8, 7, 7, 4, 4, 4], [16, 13, 12, 9, 8, 5, 5, 5], [12, 9, 6, 6, 6], [7]]⟩

def nearCounts : List ℕ := [97, 54, 81, 122, 182, 270, 396, 576, 825, 1166, 1615, 2174, 2815, 3422, 51741]

theorem nearCounts_checked : certZ 6 8 112 16 firstLevel.lo firstLevel.clip 16 265 nearCounts = true := by decide +kernel

end ShannonKEM.Slots.Level3
