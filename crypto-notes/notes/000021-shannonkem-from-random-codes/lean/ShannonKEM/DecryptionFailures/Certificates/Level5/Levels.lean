import ShannonKEM.DecryptionFailures.OneBlock.Computation
import ShannonKEM.DecryptionFailures.NotNearest.SharperComputation
/-! The constants of the two polynomials, and the counts of near codewords that all ranges share. -/
namespace ShannonKEM.Slots.Level5
open ReedSolomon InnerBlock
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def firstLevel : Level := ⟨8, 7, 27, 2, 94, 318, 296, 2, 5, [[15, 15, 15, 12, 12, 9, 9, 6, 6, 3, 3, 3, 3], [16, 12, 12, 8, 8, 7, 4], [12, 10, 9, 5, 5], [6]]⟩

def secondLevel : Level := ⟨16, 13, 43, 16845, 0, 756, 313, 2, 6, [[18, 15, 15, 12, 9, 9, 9, 9, 6, 6, 6, 6, 6, 3, 3, 3, 3], [15, 12, 11, 8, 7, 7, 4, 4, 4, 4, 4, 4], [11, 8, 5, 5, 5, 5], [6, 6, 6]]⟩

def nearCounts : List ℕ := [167, 82, 122, 177, 257, 368, 524, 738, 1024, 1397, 1867, 2416, 2988, 3423, 49986]

theorem nearCounts_checked : certZ 6 8 126 16 firstLevel.lo firstLevel.clip 16 304 nearCounts = true := by decide +kernel

end ShannonKEM.Slots.Level5
