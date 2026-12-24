import Region.RegionFileTest
import CircuitAlgebra.InstructionSet
/-! The table of an id with a region as texts see it: the region's columns lie 2^28 higher, its blocks are zero. -/
namespace RegionReader
open TowerField
variable (d : ByteArray)
def inC (c : Nat) : Bool := b0 d ≤ c / 256 % 2 ^ s d ∧ c / 256 % 2 ^ s d < b1 d
/-- all 32 copies -/
def HoldsC (w : Nat → K) : Prop := ∀ k < 32, Holds d fun y => w (y + 2 ^ (8 + s d) * k)
def mvc (c : Nat) : Nat := if inC d c ∨ 2 ^ 28 ≤ c then c + 2 ^ 28 else c
def mv (r : RowChecker.Row) : RowChecker.Row := let f := List.map fun (e : Nat × T) => (mvc d e.1, e.2); RowChecker.normR ⟨r.ps.map fun p => (f p.1, f p.2), f r.c⟩
def nar (v : Nat → K) (c : Nat) : K := if 2 ^ 28 ≤ c then v (c - 2 ^ 28) else if inC d c then 0 else v c
end RegionReader
