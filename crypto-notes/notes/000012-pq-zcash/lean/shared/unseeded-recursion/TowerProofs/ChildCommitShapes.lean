import Radius
/-! Shapes of the child's commitment. -/
namespace TowerProofs.HiddenFolds
/-- coefficient bits, dimension, row bits, rows, strata, depth, ground bits, agreement, list bound, MCA bound, ground bits of the fold coins and of the ring coin -/
structure Sh where (m k R nr t d g a L B wf wr : Nat)
def s0 : Sh := rung(⟨17, 106496, 7, 128, 56, 16, 19, 640793, 99, 1069422147850, 8, 8⟩, ⟨17, 106496, 7, 128, 76, 16, 20, 1389200, 4, 15745653054, 8, 8⟩)
def s1 : Sh := rung(⟨13, 8192, 4, 13, 36, 16, 16, 147456, 135, 191757705442, 8, 0⟩, ⟨13, 8192, 4, 13, 55, 15, 18, 301029, 6, 15656224490, 8, 0⟩)
def s2 : Sh := rung(⟨9, 512, 4, 16, 25, 16, 17, 31084, 388, 271343253479, 8, 0⟩, ⟨9, 512, 4, 16, 46, 13, 15, 42389, 9, 5597410338, 8, 0⟩)
end TowerProofs.HiddenFolds
