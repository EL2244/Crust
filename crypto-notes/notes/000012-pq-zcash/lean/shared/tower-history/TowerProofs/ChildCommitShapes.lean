/-! Shapes of the child's commitment. -/
namespace TowerProofs.HiddenFolds
/-- coefficient bits, dimension, row bits, rows, strata, depth, ground bits, agreement, list bound, MCA bound, ground bits of the fold coins and of the ring coin -/
structure Sh where (m k R nr t d g a L B wf wr : Nat)
def s0 : Sh := ⟨15, 26624, 7, 128, 44, 15, 20, 215521, 33, 2 ^ 34 - 1, 0, 0⟩
def s1 : Sh := ⟨11, 2048, 4, 13, 32, 14, 16, 35508, 93, 2 ^ 34 - 1, 0, 0⟩
def s2 : Sh := ⟨7, 128, 4, 16, 24, 13, 18, 5666, 152, 2 ^ 34 - 1, 0, 0⟩
end TowerProofs.HiddenFolds
