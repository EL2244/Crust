import Mathlib
import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.Pads.Tree.TruncatedTree
import Foundations.Bits.DegreeSmul
import Foundations.Bridge.Oracle
import Foundations.Bridge.PolySize
import Foundations.Circuit.Bilinear
import Foundations.Circuit.Degree
import Foundations.Circuit.Select
import Foundations.Math.Binomial
import Foundations.Math.BorderedDet
import Foundations.Math.Codes
import Foundations.Math.Fold
import Foundations.Math.Hasse
import Foundations.Math.Log2
import Foundations.Math.Loss
import Foundations.Math.MvPolyFun
import Foundations.Math.PolyFun
import Foundations.Math.Rank
import Foundations.Math.ReedSolomon
import Foundations.Math.Span
import Foundations.Math.Triangular
import Foundations.Math.TwoPow
import Foundations.Notions.EveryLength
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Bridge.FormulaProgram
import Foundations.PolyTime.Circuit.Advice
import Foundations.PolyTime.Circuit.LevelsClassW
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.PolyTime.Machine.Circuit
import Foundations.PolyTime.Program.Small
import Foundations.PolyTime.Search.Interpolation
import Foundations.PolyTime.Search.Kernel
import Foundations.Prob.Beside
import Foundations.Prob.Guess
import Foundations.Prob.HashGiven
import Foundations.Prob.Hits
import Foundations.Prob.Predict
import Foundations.Prob.Queries
import Foundations.Prob.Sample
import Foundations.Prob.SharedCirc
import Foundations.Prob.Stream
import Foundations.Prob.Transpose
import Foundations.Prob.Tree

/-! # The hypotheses of the sharing

The sharing along the filtration (Theorem 20.26) uses pads and rows for the tree cut off at several depths.
`PadsAndRows` asks for both at every depth. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys

/-- At whatever depth the tree of the set system `σ` is cut off, it has pads of width `idx` and all its row schemes are
secure, against size `s` with advantage `ε`. -/
structure PadsAndRows {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] (σ : System Nd C X)
    (J V Jx : Type) [Fintype J] [Fintype V] [Fintype Jx] (lam idx s : ℕ) (ε : ℝ) : Prop where
  pad : ∀ d ≤ σ.last, ∃ size, (σ.padTree J d lam).Holds idx size s ε
  rows : ∀ d ≤ σ.last, ∀ D Sg S, Disjoint D Sg → (rows (σ.padTree J d lam) V Jx D Sg S).Holds idx s ε

end Pke.IndependentFactors
