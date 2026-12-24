import Shared.Probability.Basic

/-! # The removal property -/

namespace MonotoneMatching

variable {X Y : Type}

/-- **Definition 3.3.** Draw `y` from `μ` and then `x` from `C y`, and regard the possible pairs as the edges of a weighted
bipartite graph. If the edges between `A` and `B` have weight `θ`, then they can be covered by vertices of weight
`c₁ θ ^ c₂`. -/
def HasRemoval (μ : Law Y) (C : Y → Law X) (c₁ c₂ : ℝ) : Prop :=
  ∀ (A : Set X) (B : Set Y), ∃ (A₀ : Set X) (B₀ : Set Y),
    (∀ y ∈ μ.support, ∀ x ∈ (C y).support, x ∈ A → y ∈ B → x ∈ A₀ ∨ y ∈ B₀) ∧
    (μ.bind C).pr (· ∈ A₀) + μ.pr (· ∈ B₀) ≤ c₁ * (μ.ex fun y => (C y).pr fun x => x ∈ A ∧ y ∈ B) ^ c₂

end MonotoneMatching
