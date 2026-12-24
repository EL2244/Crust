import ShannonKEM.DecryptionFailures.OneBlock.Computation
import ShannonKEM.DecryptionFailures.NotNearest.SharperComputation
/-! The constants of the two polynomials, and the counts of near codewords that all ranges share. -/
namespace ShannonKEM.Slots.Level1
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def firstLevel : Level := ⟨8, 2, 27, 2, 63, 203, 188, 2, 5, [[15, 15, 12], [15]]⟩

def secondLevel : Level := ⟨16, 8, 43, 16845, 0, 504, 199, 2, 7, [[21, 18, 18, 15, 15, 12, 9, 9, 6, 6, 6, 3, 3], [18, 15, 15, 11, 11, 8, 7, 4, 4], [14, 10, 10, 5, 5], [10, 6, 6]]⟩

def nearCounts : List ℕ := [44, 31, 49, 81, 131, 207, 328, 509, 782, 1176, 1728, 2454, 3309, 4084, 50623]

theorem nearCounts_checked : certZ 6 8 84 16 firstLevel.lo firstLevel.clip 16 189 nearCounts = true := by decide +kernel

end ShannonKEM.Slots.Level1
