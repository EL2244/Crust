import Bisection.Rule.Definition
import Shared.Probability.Gaussian.Definitions

/-! # The weights in the sums over the grid (Sections 7.2 and 7.3)

An integer `x` stands for the grid point `δ x`. -/

noncomputable section

namespace Bisection

/-- The density of a Gaussian with mean 0 and standard deviation `s`. -/
def φ (s x : ℝ) : ℝ := normalPDF (x / s) / s

/-- The probability of the label `l` at a vertex whose entering arcs sum to `s`. The paper writes `λ_l(s)`. -/
def labelProbability (l : Label) (s : ℝ) : ℝ := stdNormal.real {w | labelOf (s + σ * w) = l}

/-- The step of the grid. -/
def δ : ℝ := 1 / 32

/-- The factor by which a sum over the grid is reduced to stay below the integral. -/
def κ : ℝ := 1 - 2 / 10 ^ 9

/-- The weight of the value `x` for the field on an arc. -/
def density (x : ℤ) : ℝ := δ * φ 1 (δ * x)

/-- The weight of the value `x` on an arc, given that the two arcs behind it sum to `z`. It includes the factor `κ²`
for the double sum (7.6). The single sum (7.4) needs only `κ`, and gives the other away so that the same weights serve
both. -/
def noise (x z : ℤ) : ℝ := κ ^ 2 * δ * φ τ (δ * x - β * (δ * z))

/-- The probability of the label `l` at the grid point `s`. -/
def chance (l : Label) (s : ℤ) : ℝ := labelProbability l (δ * s)

end Bisection
