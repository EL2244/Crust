import Proof.Curve
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic

/-! # The mixed character sum over the points of a curve -/
namespace HashToGroup.Proof
open NistP

/-- The quadratic character of `x(P) - c`, and zero at the point at infinity. -/
noncomputable def xchi {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a b : F} (c : F) : Pt a b → ℤ
  | .zero => 0
  | .some x _ _ => quadraticChar F (x - c)

/-- Every sum of `χ(x(P) - c) ψ(P)` over the points of the curve has size at most `K`. -/
def CharBound (C : Curve) (K : ℝ) : Prop :=
  ∀ (c : C.F) (ψ : AddChar C.Point ℂ), ‖∑ P : C.Point, (xchi c P : ℂ) * ψ P‖ ≤ K

end HashToGroup.Proof
