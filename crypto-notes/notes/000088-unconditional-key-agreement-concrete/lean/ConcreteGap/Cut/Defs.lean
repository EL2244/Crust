import Shared.Probability.Definitions

/-!
# Random cuts of cubic graphs

The proof of security uses one fact about graphs, `RandomCuts c Λ`. It says that every cubic graph has a random cut
that takes `c` edges for each vertex, and whose colors fluctuate at most `Λ` times as much as independent ones.
-/

namespace ConcreteGap

/-- A cubic multigraph has three half-edges at each vertex, and two mates form an edge. A half-edge may be its own mate,
and then leads nowhere. -/
structure CubicGraph (V : Type) where
  mate : V × Fin 3 → V × Fin 3
  mate_mate : ∀ h, mate (mate h) = h

/-- The four colors at a vertex: its own, and those of its half-edges. They are ordered coordinate by coordinate. -/
abbrev FourColors : Type := Bool × (Fin 3 → Bool)

/-- `μ` colors the vertices and the edges of `G` at random, with few changes of color and small fluctuations. -/
structure CubicGraph.IsRandomCut {V : Type} [Fintype V] (G : CubicGraph V) (c Λ : ℝ) (μ : Law (V → FourColors)) :
    Prop where
  /-- The two halves of an edge have the same color. -/
  consistent : ∀ x ∈ μ.support, ∀ h, (x (G.mate h).1).2 (G.mate h).2 = (x h.1).2 h.2
  /-- Exchanging the two colors does not change the law. -/
  symmetric : μ.map (fun x v => (!(x v).1, fun i => !(x v).2 i)) = μ
  /-- A vertex has edges of both colors with probability at most `c`. -/
  bichromatic : ∀ v, μ.pr (fun x => ∃ i j, (x v).2 i ≠ (x v).2 j) ≤ c
  /-- Two given half-edges at a vertex differ with probability at most `2c/3`. -/
  edges_differ : ∀ v i j, μ.pr (fun x => (x v).2 i ≠ (x v).2 j) ≤ 2 * c / 3
  /-- A given half-edge differs from its vertex with probability at most `c/3`. -/
  vertex_differs : ∀ v i, μ.pr (fun x => (x v).2 i ≠ (x v).1) ≤ c / 3
  /-- Hoeffding's bound, with `Λ` times the variance, for a sum of differences of increasing functions of the four colors
  at each vertex. -/
  concentrated : ∀ (F F' : V → FourColors → ℝ) (l l' : V → ℝ), (∀ v, Monotone (F v)) → (∀ v, Monotone (F' v)) →
    (∀ v a b, F v a - F v b ≤ l v) → (∀ v a b, F' v a - F' v b ≤ l' v) →
    μ.ex (fun x => Real.exp (∑ v, (F v (x v) - F' v (x v)) - μ.ex fun x => ∑ v, (F v (x v) - F' v (x v)))) ≤
      Real.exp (Λ / 8 * ∑ v, (l v ^ 2 + l' v ^ 2))

/-- Every cubic multigraph has a random cut with the constants `c` and `Λ`. -/
def RandomCuts (c Λ : ℝ) : Prop := ∀ (V : Type) [Fintype V] (G : CubicGraph V), ∃ μ, G.IsRandomCut c Λ μ

end ConcreteGap
