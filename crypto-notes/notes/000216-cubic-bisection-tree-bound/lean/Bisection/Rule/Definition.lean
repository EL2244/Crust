import Bisection.Background.Tree
import Bisection.Rule.Messages

/-! # The min-sum rule (Section 7.1)

A Gaussian field sketches the coloring and pins the vertices where it is far from zero. The other vertices pass
messages for 241 rounds to find a cheap boundary.

The arc `(u, i)` leads from `u` to `u.step i`. The two other arcs that enter `u` are `(u.step (i + 1), i + 1)` and
`(u.step (i + 2), i + 2)`. -/

noncomputable section

namespace Bisection

/-- The noise on an arc. -/
def τ : ℝ := 3 / 64

/-- The noise at a vertex. -/
def σ : ℝ := 1 / 8

/-- The weight that gives the field on an arc the variance 1. -/
def β : ℝ := √((1 - τ ^ 2) / 2)

theorem τ_pos : 0 < τ := by norm_num [τ]

theorem σ_pos : 0 < σ := by norm_num [σ]

theorem β_sq : β ^ 2 = (1 - τ ^ 2) / 2 := Real.sq_sqrt (by norm_num [τ])

/-- The first `n` terms of the series (7.1) for the field on the arc `(u, i)`. -/
def field (Z : Site → ℝ) : ℕ → Vertex → Fin 3 → ℝ
  | 0, _, _ => 0
  | n + 1, u, i => τ * Z (.out u i) + β * (field Z n (u.step (i + 1)) (i + 1) + field Z n (u.step (i + 2)) (i + 2))

/-- The label of a vertex at which the field is `y`. -/
def labelOf (y : ℝ) : Label :=
  if y ≤ -(115 / 64) then .pinnedBlue else if y ≤ -0.0319 then .blue else if y ≤ 115 / 64 then .red else .pinnedRed

/-- The labels, given a field `X` on the arcs. The field at a vertex is the sum over the arcs that enter it, plus
noise. -/
def labelsOf (X : Vertex → Fin 3 → ℝ) (Z : Site → ℝ) (v : Vertex) : Label :=
  labelOf (∑ i, X (v.step i) i + σ * Z (.vertex v))

/-- The message on the arc `(u, i)` after `k` rounds, given the labels `ℓ`. -/
def message (ℓ : Vertex → Label) : ℕ → Vertex → Fin 3 → ℤ
  | 0, _, _ => 0
  | k + 1, u, i => Ψ (ℓ u) (message ℓ k (u.step (i + 1)) (i + 1)) (message ℓ k (u.step (i + 2)) (i + 2))

/-- The colors after `k` rounds, given the labels `ℓ`. -/
def coloring (ℓ : Vertex → Label) (k : ℕ) (v : Vertex) : Bool :=
  colorOf (ℓ v) (message ℓ k (v.step 0) 0) (message ℓ k (v.step 1) 1) (message ℓ k (v.step 2) 2)

/-- The rule with `n` terms of the series and `k` rounds. Proposition 7.1 is about `minSumRule (2 ^ 18) 241`. -/
def minSumRule (n k : ℕ) : Rule := fun Z => coloring (labelsOf (field Z n) Z) k

end Bisection
