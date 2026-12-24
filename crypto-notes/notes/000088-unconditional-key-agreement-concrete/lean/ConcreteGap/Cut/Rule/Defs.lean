import Shared.Probability.Gaussian.Definitions

/-!
# Rules and fields on the cubic tree

A *field* puts a real number on each vertex of the infinite cubic tree, and a *rule* turns it into a coloring of the
edges. Removing an edge leaves two branches. Each branch sums up its part of the field in an integer, its *vote*, and the
edge takes the sign of the sum of the two votes. A tie is decided by a fair coin that belongs to the edge.
-/

noncomputable section
namespace ConcreteGap
open MeasureTheory

/-! ## The tree -/

/-- A field on a branch, which is a rooted binary tree. The vertex `b :: w` is the vertex `w` of the subtree `b`. -/
abbrev Branch : Type := List Bool → ℝ

/-- The branch with the value `y` at its root and the two given subtrees. -/
def Branch.node (y : ℝ) (left right : Branch) : Branch
  | [] => y
  | false :: w => left w
  | true :: w => right w

/-- A vertex of the cubic tree is its center, or a vertex of one of the three branches that meet there. -/
abbrev TreeVertex : Type := Option (Fin 3 × List Bool)

/-- The branch beyond the `i`-th edge at the center. -/
def farBranch (Y : TreeVertex → ℝ) (i : Fin 3) : Branch := fun w => Y (some (i, w))

/-- The branch on the center's side of that edge. -/
def nearBranch (Y : TreeVertex → ℝ) (i : Fin 3) : Branch :=
  .node (Y none) (farBranch Y (i + 1)) (farBranch Y (i + 2))

/-! ## Rules -/

/-- A monotone rule of depth `R`. -/
structure MonotoneRule (R : ℕ) where
  vote : Branch → ℤ
  /-- The vote reads the field only down to depth `R`. -/
  isLocal : ∀ Y Y' : Branch, (∀ w, w.length ≤ R → Y w = Y' w) → vote Y = vote Y'
  monotone : Monotone vote
  measurable : Measurable fun Y => (vote Y : ℝ)
  /-- A field and its negative do not together vote above zero. (In our rules the sum is zero almost everywhere.) -/
  odd : ∀ Y : Branch, vote Y + vote (-Y) ≤ 0

/-- The probability that an edge is positive, if its two votes add up to `n`. -/
def positiveChance (n : ℤ) : ℝ := if 0 < n then 1 else if n = 0 then 1 / 2 else 0

/-- The probability, over the coins alone, that the `i`-th edge at the center is positive. -/
def MonotoneRule.edgePositive {R : ℕ} (rule : MonotoneRule R) (Y : TreeVertex → ℝ) (i : Fin 3) : ℝ :=
  positiveChance (rule.vote (farBranch Y i) + rule.vote (nearBranch Y i))

/-! ## The Markov field

The field grows outwards like an autoregressive process of order two, with variance one at each vertex. What the rule sees
is this field plus a little independent noise. -/

/-- The two coefficients of the process, and the standard deviation of the noise. -/
structure MarkovField where
  (b₁ b₂ σ : ℝ)

namespace MarkovField
variable (F : MarkovField)

/-- The range of the parameters. -/
structure Valid : Prop where
  b₂_pos : 0 < F.b₂
  b₂_lt : F.b₂ < 1 / 2
  b₁_pos : 0 < F.b₁
  b₁_lt : F.b₁ < 1 + F.b₂
  σ_pos : 0 < F.σ

/-- The covariance of the field without its noise, at each distance. -/
def ρ : ℕ → ℝ
  | 0 => 1
  | 1 => F.b₁ / (1 + F.b₂)
  | d + 2 => F.b₁ * ρ (d + 1) - F.b₂ * ρ d

/-- The standard deviation of a value, given that of one neighbor. -/
def σEdge : ℝ := √(1 - F.ρ 1 ^ 2)

/-- The standard deviation of half the difference of two siblings. -/
def σDiff : ℝ := √((1 + F.b₂) / 2 * (1 - F.ρ 1 ^ 2))

/-- The standard deviation of the mean of two siblings, given their parent and grandparent. -/
def σMean : ℝ := √((1 - 2 * F.b₂) * ((1 + F.b₂) / 2 * (1 - F.ρ 1 ^ 2)))

/-- The value at a child of a vertex with value `z`, whose parent has the value `z₀`. For standard Gaussians `a` and `b`,
the two children are `child z z₀ a b` and `child z z₀ a (-b)`. -/
def child (z z₀ a b : ℝ) : ℝ := F.b₁ * z - F.b₂ * z₀ + F.σMean * a + F.σDiff * b

/-- The names of the standard Gaussians that make a branch of depth `n`: one for the noise at its root, two for the
children, and those of the subtrees. -/
def Noise : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 3 ⊕ Noise n ⊕ Noise n

instance Noise.fintype : ∀ n, Fintype (Noise n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := fintype n; inferInstanceAs (Fintype (Fin 3 ⊕ Noise n ⊕ Noise n))

/-- The noisy field on a branch, down to depth `n`. Without noise, its root has the value `z`, and the parent of its root has
the value `z₀`. -/
def grow : (n : ℕ) → (z z₀ : ℝ) → (Noise n → ℝ) → Branch
  | 0, z, _, ξ => fun _ => z + F.σ * ξ ()
  | n + 1, z, z₀, ξ => .node (z + F.σ * ξ (.inl 0))
      (grow n (F.child z z₀ (ξ (.inl 1)) (ξ (.inl 2))) z fun k => ξ (.inr (.inl k)))
      (grow n (F.child z z₀ (ξ (.inl 1)) (-ξ (.inl 2))) z fun k => ξ (.inr (.inr k)))

/-- The values at the three neighbors of a vertex with value `z`, from three standard Gaussians. -/
def neighbors (z e a b : ℝ) : Fin 3 → ℝ :=
  let z₀ := F.ρ 1 * z + F.σEdge * e
  ![z₀, F.child z z₀ a b, F.child z z₀ a (-b)]

/-- The noisy field within distance `R + 1` of the center, as a linear function of standard Gaussians. -/
def sample (R : ℕ) (ξ : Fin 5 ⊕ Fin 3 × Noise R → ℝ) : TreeVertex → ℝ
  | none => ξ (.inl 0) + F.σ * ξ (.inl 1)
  | some (i, w) =>
    F.grow R (F.neighbors (ξ (.inl 0)) (ξ (.inl 2)) (ξ (.inl 3)) (ξ (.inl 4)) i) (ξ (.inl 0))
      (fun k => ξ (.inr (i, k))) w

/-- Under some monotone rule of depth `R`, a vertex has edges of both signs with probability at most `c`. By symmetry this
says that two of its edges differ with probability at most `2c/3`, or are both positive with probability at least
`1/2 - c/3`. -/
def HasRule (R : ℕ) (c : ℝ) : Prop :=
  ∃ rule : MonotoneRule R,
    1 / 2 - c / 3 ≤ ∫ ξ, rule.edgePositive (F.sample R ξ) 1 * rule.edgePositive (F.sample R ξ) 2 ∂stdGaussian _

end MarkovField
end ConcreteGap
