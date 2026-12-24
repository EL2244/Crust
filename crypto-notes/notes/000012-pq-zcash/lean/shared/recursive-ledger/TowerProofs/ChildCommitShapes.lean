/-! Shapes of the child's commitment. -/
namespace TowerProofs.HiddenFolds
/-- coefficient bits, dimension, row bits, rows, strata, depth, ground bits, agreement, list bound, MCA bound, ground bits of the fold coins and of the ring coin -/
structure Sh where (m k R nr t d g a L B wf wr : Nat)
def s0 : Sh := ⟨17, 106496, 7, 128, 56, 16, 19, 640793, 99, 1069422147850, 8, 8⟩
def s1 : Sh := ⟨13, 8192, 4, 13, 36, 16, 16, 147456, 135, 191757705442, 8, 0⟩
def s2 : Sh := ⟨9, 512, 4, 16, 25, 16, 17, 31084, 388, 271343253479, 8, 0⟩
end TowerProofs.HiddenFolds
