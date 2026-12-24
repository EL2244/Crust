import CollisionMemory.Clusters.Dial

/-! # How strongly a state depends on its input (Section 6.2) -/

noncomputable section
namespace CollisionMemory
open Finset Shared.Quantum
variable {X Γ E : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Fintype E]

/-- The difference operator `D_{j,y}`. -/
def difference (j : X) (y : Γ) (G : (X → Γ) → Ket E) : (X → Γ) → Ket E := fun g => G (raise j y g) - G g

/-- The paper's `Σ_k`: the sum of the squared differences of order `k` at the input `g`, with the values `y`, over all
`k`-tuples of positions. -/
def sensitivity : (k : ℕ) → (y : Fin k → Γ) → (G : (X → Γ) → Ket E) → (g : X → Γ) → ℝ
  | 0, _, G, g => normSq (G g)
  | k + 1, y, G, g => ∑ j, sensitivity k (Fin.tail y) (difference j (y 0) G) g

/-- In root mean square, `Σ_k` is at most `B² Δ^k`. The values `y` are weighted by the rates of their clusters. -/
def Clusters.HasMoments [Nonempty Γ] (c : Clusters Γ) (Δ B : ℝ) (G : (X → Γ) → Ket E) : Prop :=
  ∀ k, ∑ y : Fin k → Γ, (∏ i, c.rate (y i)) * (unif (X → Γ)).ex (fun g => sensitivity k y G g ^ 2) ≤ B ^ 4 * Δ ^ (2 * k)

end CollisionMemory
