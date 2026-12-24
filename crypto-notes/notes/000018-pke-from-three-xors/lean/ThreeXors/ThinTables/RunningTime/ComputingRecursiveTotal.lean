import Mathlib
import ThreeXors.Pads.Tree.SizesOfSegments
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
import Foundations.PolyTime.Bridge.Regime
import Foundations.PolyTime.Calculus.Budget
import Foundations.PolyTime.Circuit.Advice
import Foundations.PolyTime.Circuit.LevelsClassW
import Foundations.PolyTime.Program.Small
import Foundations.PolyTime.Search.Draw
import Foundations.PolyTime.Search.Interpolation
import Foundations.PolyTime.Search.Kernel
import Foundations.Prob.Hits
import Foundations.Prob.Plant

/-! The sizes of the segments of the tree are given by a recursion whose depth is a constant (Construction 18.13), so
they can be computed in polynomial time. This is a step of Proposition 29.9(a). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Filter Unif

variable {α : Type} {e : α → Unif.Tree}

/-- The total size of the first r segments is computable in polynomial time, if the exponent k and a bound R on r are
constants. The recursion is unrolled for each of the finitely many values of r. -/
theorem ptime_total {A b c r : α → ℕ} (hA : PTime e A) (hb : PTime e b) (hc : PTime e c) (k : ℕ) (hr : PTime e r)
    {R : ℕ} (le : ∀ a, r a ≤ R) : PTime e fun a => total (A a) (b a) (c a) k (r a) := by
  have fixed (i : ℕ) : PTime e fun a => total (A a) (b a) (c a) k i := by
    induction i with
    | zero => exact .const 0
    | succ i ih =>
      unfold total
      ptime
  exact .constCases (I := Fin (R + 1)) (i := fun a => ⟨r a, Nat.lt_succ_of_le (le a)⟩) (fun i => fixed i) hr

end Pke.Keys
