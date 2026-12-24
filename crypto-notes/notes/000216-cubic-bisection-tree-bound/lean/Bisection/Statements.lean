import Bisection.Definitions

/-! # The results of the paper -/

open Finset MeasureTheory Filter Topology Real

namespace Bisection

/-- **Theorem 1.1.** Every cubic multigraph on `N ≥ 2 ^ 525000` vertices has a bisection that cuts at most `0.1202 N`
edges. -/
def SmallBisections : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
    2 ^ 525000 ≤ Fintype.card V → HasBisection G (0.1202 * Fintype.card V)

/-- Theorem 1.1 for graphs without loops or parallel edges. This statement uses only Mathlib's definitions. -/
def SmallBisectionsOfSimpleGraphs : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree 3 →
    2 ^ 525000 ≤ Fintype.card V →
      ∃ S : Finset V, 2 * #S = Fintype.card V ∧ (#(G.interedges S Sᶜ) : ℝ) ≤ 0.1202 * Fintype.card V

/-! ## From the tree to any graph (Sections 3 and 6) -/

/-- **Lemma 6.2 (transfer).** A local rule gives a random coloring of every cubic multigraph, from one uniform variable
at each vertex, that (a) makes each vertex red just as often, (b) cuts no edge more often, and (c) has the same radius. -/
def Transfer : Prop :=
  ∀ R col, IsLocalRule R col → ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
    ∃ col' : (V → ℝ) → V → Bool, Measurable col' ∧
      (∀ w, (uniforms V).real {U | col' U w = true} = redProbability col) ∧
      (∀ e, (uniforms V).real {U | col' U (G.tail e) ≠ col' U (G.head e)} ≤ cutProbability col) ∧
      ∀ w, DependsOn (col' · w) {w' | G.toSimpleGraph.edist w w' ≤ R}

/-- **Lemma 6.3 (rebalancing).** Any cut can be made into a bisection, at the price of one edge for each vertex that
has to move, and two more. -/
def Rebalancing : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
    ∀ W : Finset V, HasBisection G (#(G.cut W) + |(#W : ℝ) - Fintype.card V / 2| + 2)

/-- **Theorem 6.4.** A local rule of radius `R`, cut probability `ν` and bias `ε` gives every cubic multigraph on `N`
vertices a bisection that cuts at most `(3ν/2 + ε) N + 2^R √N + 2` edges. -/
def BisectionFromRule : Prop :=
  ∀ R col, IsLocalRule R col → ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
    HasBisection G ((3 / 2 * cutProbability col + bias col) * Fintype.card V + 2 ^ R * √(Fintype.card V) + 2)

/-- **The tree is the worst case** (`c_worst ≤ c_local` in Section 5). If a local rule beats the constant `c` on the
tree, then all large cubic multigraphs have bisections that cut at most `c` edges per vertex. -/
def TreeIsWorstCase : Prop :=
  ∀ R col, IsLocalRule R col → ∀ c, 3 / 2 * cutProbability col + bias col < c → ∃ N₀ : ℕ,
    ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
      N₀ ≤ Fintype.card V → HasBisection G (c * Fintype.card V)

/-! ## Rules that are analyzed by hand (Section 2 and Corollary 6.5) -/

/-- Lyons's rule is local and unbiased, and the number of edges per vertex that it cuts tends to a limit below 0.1623,
which is less than 1/6. -/
def LyonsBound : Prop :=
  (∀ R, IsLocalRule R (lyonsRule R) ∧ bias (lyonsRule R) = 0) ∧
    Tendsto (fun R => 3 / 2 * cutProbability (lyonsRule R)) atTop (𝓝 (3 / (2 * π) * arccos (2 * √2 / 3))) ∧
    3 / (2 * π) * arccos (2 * √2 / 3) < 0.1623

/-- The majority rule is local and unbiased, and for all large `R` it cuts fewer than 0.1404 edges per vertex. -/
def MajorityBound : Prop :=
  (∀ R, IsLocalRule (R + 1) (majorityRule R) ∧ bias (majorityRule R) = 0) ∧
    ∃ R₀, ∀ R ≥ R₀, 3 / 2 * cutProbability (majorityRule R) < 0.1404

/-- **Corollary 6.5.** The bound `0.1404 N`. It is weaker than Theorem 1.1, but its proof needs no computation. -/
def BisectionsByHand : Prop :=
  ∃ N₀ : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
    N₀ ≤ Fintype.card V → HasBisection G (0.1404 * Fintype.card V)

/-! ## The rule that is analyzed by computer (Section 7 and Appendix A) -/

/-- The three properties of the rule in Proposition 7.1. -/
def IsGoodRule (col : Rule) : Prop :=
  IsLocalRule (2 ^ 18 + 241) col ∧ cutProbability col ≤ 0.08012 ∧ bias col ≤ 0.00001

/-- **Proposition 7.1.** There is a local rule of radius `2^18 + 241` whose cut probability is at most 0.08012 and whose
bias is at most 0.00001. -/
def GoodRuleExists : Prop := ∃ col, IsGoodRule col

/-- **Proposition A.1.** There is a rule as in Proposition 7.1 for which one can select stars and pairs, with radius
`2^18 + 250`, so that (a) a vertex is the center of a selected red star with probability 0.00094 and of a blue one with
probability 0.00075, an edge is a selected pair of a given color with probability 0.00169, and (b) no edge joins
selected sets of different colors. -/
def StarsAndPairs : Prop :=
  ∃ col Selected, IsGoodRule col ∧ IsSelection (2 ^ 18 + 250) col Selected ∧
    (∀ v c, (gaussians (Site ⊕ Vertex)).real {Z | Selected Z (starAt v) ∧ col (Z ∘ .inl) v = c} =
      if c then 0.00094 else 0.00075) ∧
    (∀ u v c, tree.Adj u v → (gaussians (Site ⊕ Vertex)).real {Z | Selected Z {u, v} ∧ col (Z ∘ .inl) v = c} = 0.00169) ∧
    ∀ Z K K', Selected Z K → Selected Z K' → ∀ u ∈ K, ∀ v ∈ K', tree.Adj u v → col (Z ∘ .inl) u = col (Z ∘ .inl) v

/-! ## The definitions mean what they should -/

/-- `tree` is connected and has no cycle, and each vertex has three neighbors. -/
def TreeIsCubicTree : Prop := tree.IsTree ∧ (∀ v, (tree.neighborSet v).ncard = 3) ∧ tree.Adj root root'

/-- A local rule has the same probabilities at every vertex and on every edge. -/
def SameEverywhere : Prop :=
  ∀ R col, IsLocalRule R col →
    (∀ v, (gaussians Site).real {Z | col Z v = true} = redProbability col) ∧
    ∀ u v, tree.Adj u v → (gaussians Site).real {Z | col Z u ≠ col Z v} = cutProbability col

/-- There are arbitrarily large cubic graphs that have no bisection with `c` edges per vertex, for some `c > 0`. -/
def WideGraphsExist : Prop :=
  ∃ c > (0 : ℝ), ∀ N₀ : ℕ, ∃ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)),
    N₀ ≤ N ∧ G.IsSimple ∧ G.IsRegularOfDegree 3 ∧ ¬HasBisection G (c * N)

/-- Local rules cannot cheat: there is a `c > 0` that none of them beats, whatever its radius. -/
def NoFreeRule : Prop := ∃ c > (0 : ℝ), ∀ R col, IsLocalRule R col → c ≤ 3 / 2 * cutProbability col + bias col

end Bisection
