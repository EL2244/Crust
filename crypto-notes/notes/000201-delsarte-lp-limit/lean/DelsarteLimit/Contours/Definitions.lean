import DelsarteLimit.Sheet.Properties

/-! # The integrals of Section 10

The files of this folder estimate the integral of a single term around the ring. As in the paper, a term of relative
weight `x` is *light* if `x` is below the limiting distance of its side, and is a *bulk* term otherwise. The results are
`flux_le` (a term contributes no more than its excess), `le_flux` (a light term contributes nearly that much, and with
a positive sign) and `cauchyPart_le` (the first of these with a pole on the real axis). -/

noncomputable section

open Set Real

namespace DelsarteLimit

/-- Cauchy's formula on the ring writes the value of `f` at a real point `s` as the sum of two integrals, one over each
edge. We define the inner part as the difference, and show in `Residue.lean` that it is an integral too. -/
def cauchyPart (σ s : ℝ) (f : ℂ → ℂ) : Edge → ℝ
  | .outer => -(2 * s / π * flux σ fun q => f q / (q ^ 2 - s ^ 2))
  | .inner => (f s).re + 2 * s / π * flux σ fun q => f q / (q ^ 2 - s ^ 2)

namespace Sheet

variable (U : Sheet) (e : Edge)

/-- The term of weight `j`, without its coefficient, multiplied by the test function. -/
def monomial (N j : ℕ) (q : ℂ) : ℂ := U.P₀ e q ^ (N - j) * U.P₁ e q ^ j

/-- `f` is no larger than a term of relative weight `x` whose coefficient is `K` times its allowance. -/
def Dominated (x : ℝ) (N : ℕ) (K : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ q ∈ quarter, ‖f q‖ ≤ K * exp (N * (U.height e x q - U.level e x))

end Sheet

end DelsarteLimit
