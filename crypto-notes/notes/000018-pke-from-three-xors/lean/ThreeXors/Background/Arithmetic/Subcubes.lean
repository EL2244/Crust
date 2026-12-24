import Foundations.Bits.Coeff
import Foundations.Circuit.Majority
import Foundations.Math.BinomialMod2
import Foundations.Math.MatrixRank
import Foundations.Prob.Hiding
import Foundations.Extra

/-! Defines, for a finite set `U` of coordinates, the subcube of vectors over F2 that vanish outside `U` (`cube`),
and the restriction of a vector to `U`, which sets its other coordinates to zero (`restrictTo`). -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Finset

variable {V : Type}

/-- The vectors that are zero at every coordinate not in `U`. -/
def cube [Fintype V] [DecidableEq V] (U : Finset V) : Finset (V → F2) := {b | ∀ v ∉ U, b v = 0}

/-- The vector equal to `c` on `U` and zero off `U`. -/
def restrictTo [DecidableEq V] (U : Finset V) (c : V → F2) : V → F2 := fun v => if v ∈ U then c v else 0

end Pke.Obf
