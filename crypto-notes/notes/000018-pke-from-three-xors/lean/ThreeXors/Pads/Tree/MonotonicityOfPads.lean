import Mathlib
import ThreeXors.Pads.Tree.DefinitionOfPads
import Foundations.Circuit.Bilinear
import Foundations.Math.Binomial
import Foundations.Math.BorderedDet
import Foundations.Math.Codes
import Foundations.Math.Hasse
import Foundations.Math.PolyFun
import Foundations.Math.ReedSolomon
import Foundations.Math.Span
import Foundations.Math.Triangular
import Foundations.Math.TwoPow
import Foundations.PolyTime.Bits.Linear
import Foundations.PolyTime.Bridge.FormulaProgram
import Foundations.PolyTime.Circuit.Advice
import Foundations.PolyTime.Circuit.LevelsClassW
import Foundations.PolyTime.Program.Small
import Foundations.PolyTime.Search.Interpolation
import Foundations.PolyTime.Search.Kernel
import Foundations.Prob.Hits
import Foundations.Prob.Sample

/-! The statement that a tree has pads (`PadTree.Holds`) remains true with a larger bound on the circuits for the
factors, smaller distinguishers and a larger advantage (`PadTree.Holds.mono`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Filter Notions

/-- Pads remain pads when all the bounds are weakened. -/
theorem PadTree.Holds.mono {X : Type} [Fintype X] [DecidableEq X] {T : PadTree X} {idx size size' s s' : ℕ} {ε ε' : ℝ}
    (h : T.Holds idx size s ε) (hs : size ≤ size') (hl : s' ≤ s) (he : ε ≤ ε') : T.Holds idx size' s' ε' :=
  fun D S A B _ _ hA hB =>
  let ⟨P, Q, hP, hQ, cP, cQ, hides⟩ := h D S A B hA hB
  ⟨P, Q, hP, hQ, cP.mono hs, cQ.mono hs, hides.mono hl he⟩

end Pke.Keys
