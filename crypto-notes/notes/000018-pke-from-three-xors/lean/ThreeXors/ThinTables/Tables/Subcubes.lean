import ThreeXors.ThinTables.Tables.BlindTables

/-! # Subcubes

Two points lie in the same V-subcube if they agree outside the set of coordinates V (`Agree`). The table `agreeOn L b`
is the indicator, written [x|L = b] in the paper, of the points that coincide with b on L. The points in `cubeOn L`
stand for the assignments to the coordinates in L. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Pke.Keys Finset

variable {X : Type}

/-- `x` and `y` coincide outside `V`, that is, they belong to the same `V`-subcube. -/
def Agree (V : Finset X) (x y : X → F2) : Prop := ∀ c ∉ V, x c = y c

variable [DecidableEq X]

/-- The indicator of the points that coincide with `b` on `L`. -/
def agreeOn (L : Finset X) (b : X → F2) : Table X := fun x => if ∀ c ∈ L, x c = b c then 1 else 0

variable [Fintype X]

/-- The set of points whose coordinates outside `L` are all zero. -/
def cubeOn (L : Finset X) : Finset (X → F2) := {b | ∀ c ∉ L, b c = 0}

end Pke.BiasedNoise
