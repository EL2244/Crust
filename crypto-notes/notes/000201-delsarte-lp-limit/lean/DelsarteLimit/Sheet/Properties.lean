import DelsarteLimit.Sheet.Geometry

/-! # Everything that we need to know about the sheet (Proposition 7.1)

Multiplied by the test function `Φ ≈ e^(-N U)`, each term of the MacWilliams identity becomes a monomial
`P₀^(N - j) P₁^j` in two functions of `q`. There is one such pair for each side of the identity. The ratio `P₁ / P₀` is
the paper's `t` for the inner edge and its `z` for the outer edge. In these terms the two sides have the same
properties, so the paper's Cases A and B become one case.

Only relative weights `j / N` up to `1/2` matter here. As in the paper's Table 3, a monomial is *light* if this weight
is below the limiting distance of its side, and otherwise belongs to the *bulk*.

The contour integrals and the erasure are carried out for any sheet with the properties in this file.
`Construction.lean` builds one for every modulus. -/

noncomputable section

open Set Real

namespace DelsarteLimit

/-- The sheet over the quarter disc, as the contour integrals use it. -/
structure Sheet where
  /-- The length of the slit. -/
  σ : ℝ
  σ_mem : σ ∈ Ioc 0 1
  /-- How far the functions continue beyond the corners. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- The rate of each side: `R` for the outer edge and `1 - R` for the inner. -/
  rate : Edge → ℝ
  rate_add : ∀ e, rate e + rate e.other = 1
  /-- The limiting distance of each side: `β` for the outer edge and `α` for the inner. -/
  dist : Edge → ℝ
  dist_mem : ∀ e, dist e ∈ Ioo 0 (1 / 2)
  P₀ : Edge → ℂ → ℂ
  P₁ : Edge → ℂ → ℂ
  regular₀ : ∀ e, Regular ρ (P₀ e)
  regular₁ : ∀ e, Regular ρ (P₁ e)
  /-- The two pairs are related by the MacWilliams substitution. -/
  P₀_other : ∀ e q, P₀ e.other q = ((2 : ℝ) ^ (-rate e) : ℝ) * (P₀ e q + P₁ e q)
  P₁_other : ∀ e q, P₁ e.other q = ((2 : ℝ) ^ (-rate e) : ℝ) * (P₀ e q - P₁ e q)
  /-- `0 < |t| ≤ 1` and `0 < |z| ≤ 1`. -/
  P₁_ne_zero : ∀ e, ∀ q ∈ quarter, P₁ e q ≠ 0
  norm_le : ∀ e, ∀ q ∈ quarter, ‖P₁ e q‖ ≤ ‖P₀ e q‖
  P₁_pos : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, 0 < (P₁ e x).re
  /-- On the cut, the test function has a constant phase and `t` is imaginary. -/
  phase : ℝ
  on_cut : ∀ q ∈ cut σ, (P₀ .inner q * Complex.exp (-phase * Complex.I)).im = 0 ∧
    (P₁ .inner q * Complex.exp (-phase * Complex.I)).re = 0
  /-- A function with another constant phase on the cut. It plays the part of `log t` in the paper's factor `t^ν`. -/
  turn : ℂ → ℂ
  regular_turn : Regular ρ turn
  turn_cut : ∀ q ∈ cut σ, (turn q).im = π / 2
  /-- The weight that the point of frequency `θ` on an edge stands for. -/
  edgeWeight : Edge → ℝ → ℝ
  edgeWeight_continuousOn : ∀ e, ContinuousOn (edgeWeight e) (Icc 0 (e.maxFreq σ))
  edgeWeight_strictMonoOn : ∀ e, StrictMonoOn (edgeWeight e) (Icc 0 (e.maxFreq σ))
  edgeWeight_zero : ∀ e, edgeWeight e 0 = dist e
  edgeWeight_le : ∀ e, edgeWeight e (e.maxFreq σ) ≤ 1 / 2
  /-- Along each edge the sheet touches that edge's ceiling: `|P₀| + |P₁| = 1`. -/
  norm_on_edge : ∀ e, ∀ θ ∈ Icc 0 (e.maxFreq σ), ‖P₀ e (e.path θ)‖ = 1 - edgeWeight e θ
  /-- The modulus of the ratio selects the weight, and its argument is the frequency. -/
  ratio_on_edge : ∀ e, ∀ θ ∈ Icc 0 (e.maxFreq σ),
    P₁ e (e.path θ) =
      (edgeWeight e θ / (1 - edgeWeight e θ) : ℝ) * Complex.exp (-(e.dir * θ) * Complex.I) * P₀ e (e.path θ)
  /-- A light term decreases along the opposite edge. -/
  antitoneOn_other : ∀ e, ∀ x ∈ Icc 0 (dist e),
    AntitoneOn (fun θ => (1 - x) * log ‖P₀ e (e.other.path θ)‖ + x * log ‖P₁ e (e.other.path θ)‖)
      (Icc 0 (e.other.maxFreq σ))
  /-- The weight whose term has a critical point at a given real point. It is `J` for the inner edge and
  `(1 - S) / 2` for the outer. -/
  saddleWeight : Edge → ℝ → ℝ
  /-- The logarithmic derivative of `P₁ / P₀` on the real axis. -/
  slope : Edge → ℝ → ℝ
  hasDerivAt₀ : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (P₀ e) ((-saddleWeight e x * slope e x : ℝ) * P₀ e x) x
  hasDerivAt₁ : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (P₁ e) (((1 - saddleWeight e x) * slope e x : ℝ) * P₁ e x) x
  slope_neg : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, e.dir * slope e x < 0
  /-- Towards an edge the saddle weight rises from `0` to a nondegenerate maximum, which is the limiting distance. -/
  saddleWeight_other : ∀ e, saddleWeight e e.other.corner = 0
  saddleWeight_corner : ∀ e, saddleWeight e e.corner = dist e
  saddleWeight_deriv : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, x ≠ e.corner → ∃ d, HasDerivAt (saddleWeight e) d x ∧ 0 < e.dir * d
  saddleWeight_deriv_corner : ∀ e, HasDerivAt (saddleWeight e) 0 e.corner
  saddleWeight_le : ∀ e, ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, saddleWeight e x ≤ dist e - c * (x - e.corner) ^ 2

namespace Sheet

variable (U : Sheet) (e : Edge)

/-- The exponent of the monomial of relative weight `x` at the point `q`. -/
def height (x : ℝ) (q : ℂ) : ℝ := (1 - x) * log ‖U.P₀ e q‖ + x * log ‖U.P₁ e q‖

/-- The saddle of the light monomial of relative weight `x`. -/
def saddle (x : ℝ) : ℝ := Function.invFunOn (U.saddleWeight e) (Icc 0 1) x

/-- The greatest height of a monomial on its contour. A light monomial attains it at its saddle, and a bulk monomial on
its edge. The paper's *allowance* for the coefficient is `e^(-N · level)`. -/
def level (x : ℝ) : ℝ :=
  if x < U.dist e then U.height e x (U.saddle e x) else x * log x + (1 - x) * log (1 - x)

end Sheet

/-- The sheet as the erasure uses it. Here `φ` is a kind of Legendre transform of the paper's function of that name: the
two add up to `log (1 + t q)`. Its real part is again a sheet under two ceilings. It equals `R log 2` on the circle. On
the imaginary axis it is at most `log |1 + q|`, with equality on the slit. The paper's `J` is `q φ'` and its `S` is
`q + (1 - q²) φ'`. -/
structure DualSheet (R α β : ℝ) where
  /-- The length of the slit. -/
  σ : ℝ
  σ_mem : σ ∈ Ioc 0 1
  φ : ℂ → ℂ
  φ' : ℂ → ℂ
  continuousOn : ContinuousOn φ quarter
  continuousOn' : ContinuousOn φ' quarter
  hasDerivAt : ∀ q ∈ halfDisc, HasDerivAt φ (φ' q) q
  im_real : ∀ x ∈ Icc (0 : ℝ) 1, (φ x).im = 0
  im_cut : ∀ q ∈ cut σ, (φ q).im = (φ Complex.I).im
  re_circle : ∀ q ∈ quarter, ‖q‖ = 1 → (φ q).re = R * log 2
  re_slit : ∀ q ∈ quarter, q.re = 0 → q.im ≤ σ → (φ q).re = log ‖1 + q‖
  re_axis_le : ∀ q ∈ quarter, q.re = 0 → (φ q).re ≤ log ‖1 + q‖
  /-- The weight `J` is at least `α` on the circle. -/
  le_J : ∀ q ∈ quarter, ‖q‖ = 1 → α ≤ (q * φ' q).re
  /-- The weight `(1 - Re S) / 2` is at least `β` on the imaginary axis. -/
  S_le : ∀ q ∈ quarter, q.re = 0 → (q + (1 - q ^ 2) * φ' q).re ≤ 1 - 2 * β

end DelsarteLimit
