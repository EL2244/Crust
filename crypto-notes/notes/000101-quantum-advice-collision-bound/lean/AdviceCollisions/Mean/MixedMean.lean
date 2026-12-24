import CollisionMemory.Clusters.Dial

/-!
# Clusters of several sizes (Section 6.2)

The values lie in a linear order `Γ`. Each position starts with an independent value, clusters write values at random sets of
positions, and a position ends with the largest value that it has seen. At the setting `θ`, a cluster of the usual size contains
a position with probability about `θ²`. The larger the clusters are, the fewer there are of them: a position always joins
`c.rate y` clusters with the value `y` on average.

The characters are those of `CollisionMemory/Clusters`. For thresholds `a`, the function `character a` is `1` if every position is
at most its threshold, and otherwise `0`. Its coefficient in `φ` is `hat φ a`, and its mean at the starting values is `c.prior a`.
The positions at which the value `y` would turn it to zero are `exposed a y`, so their number is the paper's `-σ(y)`.
-/

noncomputable section
namespace AdviceCollisions
open Finset CollisionMemory

/-- A **mixing distribution** (Definition 6.4). A share `weight m` of the values is written by clusters of the kind `m`. Such a
cluster, if its value is `y`, has `size y m` times the usual size. Unlike the paper's, the sizes need not be integers. -/
structure Mixture (Γ Kind : Type) [Fintype Kind] where
  weight : Kind → ℝ
  size : Γ → Kind → ℝ
  weight_nonneg : ∀ m, 0 ≤ weight m
  sum_weight : ∑ m, weight m = 1
  size_pos : ∀ y m, 0 < size y m
  /-- Large clusters are rare. The paper asks for `p_m ≤ 2 ^ (1 - m)`, and derives this as its equation (6.2). -/
  light : ∀ y, ∑ m, weight m * Real.exp (size y m / 5) ≤ 2

variable {X Γ Kind : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype Kind]

/-- The mean `Ψ(θ, p)` of `φ` at the setting with `θ² = s`. A character is `1` if every cluster misses the positions that are
exposed to its value, and the exponential is the probability of that. The formula makes sense for complex settings and weights. -/
def mixedMean (c : Clusters Γ) (size : Γ → Kind → ℝ) (weight : Kind → ℂ) (s : ℂ) (φ : (X → Γ) → ℂ) : ℂ :=
  ∑ a, hat φ a * (c.prior a * Complex.exp (∑ y, ∑ m, c.rate y * weight m * expSlope (size y m * s) (-(exposed a y).card)))

end AdviceCollisions
