import Radius
/-! Shapes of the child's commitment. -/
namespace TowerProofs.AgreeCount
/-- coefficient bits, dimension, row bits, rows, strata, depth, ground bits, agreement, list bound, MCA bound -/
structure Sh where (m k R nr t d g a L B : Nat)
def s0 : Sh := ⟨15, 26624, 7, 128, 44, 15, 20, 215521, 33, 49 * 10 ^ 12⟩
def s1 : Sh := ⟨11, 2048, 4, 13, 32, 14, 16, 35508, 93, 438 * 10 ^ 12⟩
def s2 : Sh := rung(⟨7, 128, 4, 16, 24, 13, 18, 5666, 152, 355 * 10 ^ 12⟩, ⟨7, 128, 4, 16, 34, 13, 15, 21785, 13, 12371348399⟩)
def so : Sh := ⟨7, 128, 4, 16, 24, 13, 18, 5666, 152, 355 * 10 ^ 12⟩
end TowerProofs.AgreeCount
