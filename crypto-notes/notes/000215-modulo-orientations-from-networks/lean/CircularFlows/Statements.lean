import CircularFlows.Definitions

/-! # Statements

The numbers are those of the paper, and `l` is its λ. `Nontrivial V` says that there are at least two vertices. The paper's graphs
have no loops. Here the theorems on flows and orientations allow loops, and the examples have none. -/

namespace CircularFlows
open CircularFlows Finset
open scoped Pointwise

/-! ## Orientations -/

/-- The theorem of Nash-Williams and Tutte: there are `m` edge-disjoint spanning trees if and only if τ ≥ m. -/
def TreePacking : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E) (m : ℕ),
    G.HasDisjointSpanningTrees m ↔ m ≤ G.strength

/-- τ is the largest number of spanning trees that the graph packs fractionally. -/
def FractionalTreePacking : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E), IsGreatest {t | G.PacksFractionally t} G.strength

/-- Inequality (1.1): a λ-edge-connected graph with `n` vertices has τ ≥ λ n / (2 (n - 1)), and so τ > λ / 2. -/
def StrengthFromConnectivity : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E) (l : ℕ), 1 ≤ l → G.IsEdgeConnected l →
    (l * Fintype.card V / (2 * (Fintype.card V - 1)) : ℝ) ≤ G.strength ∧ (l / 2 : ℝ) < G.strength

/-- **Theorem 1.1.** With `m` edge-disjoint spanning trees, the out-degrees can be prescribed modulo `m`, provided that they
add up to the number of edges. -/
def PrescribedOutDegrees : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E) (m : ℕ), 1 ≤ m → G.HasDisjointSpanningTrees m →
    ∀ α : V → ℤ, ∑ v, α v ≡ Fintype.card E [ZMOD m] →
      ∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.HasOutDegreesModulo m α

/-- **Theorem 1.1, last sentence, and its converse from Section 6.** The orientation can always be chosen strongly connected
if and only if τ > m. -/
def StronglyConnectedOutDegrees : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E) (m : ℕ), 1 ≤ m →
    (m < G.strength ↔ ∀ α : V → ℤ, ∑ v, α v ≡ Fintype.card E [ZMOD m] →
      ∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.HasOutDegreesModulo m α ∧ D.IsStronglyConnected)

/-- **Corollary 1.2.** Every (4k + 2)-edge-connected graph has a strongly connected modulo (2k + 1)-orientation. The case
`k = 0`, which the paper leaves out, is Robbins' theorem. -/
def ModuloOrientations : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (k : ℕ), G.IsEdgeConnected (4 * k + 2) →
    ∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.IsBalancedModulo (2 * k + 1) ∧ D.IsStronglyConnected

/-- Corollary 1.2 for simple graphs, in the terms of Mathlib alone. There `IsEdgeConnected l` says that the graph stays connected
when fewer than `l` edges are deleted. The directed graph `D` has the edges of `G`, each in only one direction. Its out-degrees
are congruent to its in-degrees, and it is strongly connected. -/
def ModuloOrientationsOfSimpleGraphs : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), G.IsEdgeConnected (4 * k + 2) →
    ∃ D : Digraph V, D.toSimpleGraphInclusive = G ∧ (∀ u v, D.Adj u v → ¬D.Adj v u) ∧
      (∀ v, {w | D.Adj v w}.ncard ≡ {u | D.Adj u v}.ncard [MOD 2 * k + 1]) ∧ ∀ u v, Relation.ReflTransGen D.Adj u v

/-! ## Circular flows -/

/-- The circular flow number φ_c exists exactly for the bridgeless graphs. `G.HasCircularFlow r` means φ_c ≤ r, and
`G.FlowNumberBelow r` means φ_c < r. -/
def FlowNumberExists : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), (G.IsBridgeless ↔ ∃ φ, G.HasFlowNumber φ) ∧
    ∀ φ r, G.HasFlowNumber φ → (G.HasCircularFlow r ↔ φ ≤ r) ∧ (G.FlowNumberBelow r ↔ φ < r)

/-- For an integer `r ≥ 2`, a nowhere-zero `r`-flow exists if and only if φ_c ≤ r. -/
def NowhereZeroIffCircular : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r : ℕ), 2 ≤ r →
    (G.HasNowhereZeroFlow r ↔ G.HasCircularFlow r)

/-- A modulo (2k + 1)-orientation exists if and only if φ_c ≤ 2 + 1/k (Jaeger). -/
def OrientationIffCircular : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (k : ℕ), 1 ≤ k →
    (G.HasModuloOrientation (2 * k + 1) ↔ G.HasCircularFlow (2 + 1 / k))

/-- **Theorem 1.3.** A connected bridgeless graph has τ > 1, and a graph with τ > 1 has φ_c ≤ 2τ / (τ - 1). -/
def FlowsFromStrength : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E),
    (G.IsConnected → G.IsBridgeless → 1 < G.strength) ∧
    (1 < G.strength → G.HasCircularFlow (2 * G.strength / (G.strength - 1)))

/-- The same bound, as the abstract states it: a graph that fractionally packs `t > 1` spanning trees has φ_c ≤ 2t / (t - 1). -/
def FlowsFromPacking : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (t : ℝ), 1 < t → G.PacksFractionally t →
    G.HasCircularFlow (2 * t / (t - 1))

/-- At edge-connectivity λ ≥ 3, φ_c < 2 + 4 / (λ - 2). -/
def FlowsFromConnectivity : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (l : ℕ), 3 ≤ l → G.IsEdgeConnected l →
    G.FlowNumberBelow (2 + 4 / (l - 2))

/-- **Theorem 1.4.** For odd λ ≥ 3, the same bound holds if only the odd cuts have at least λ edges. -/
def FlowsFromOddCuts : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (l : ℕ), 3 ≤ l → Odd l → G.IsOddEdgeConnected l →
    G.FlowNumberBelow (2 + 4 / (l - 2))

/-- **Seymour's theorem.** Every bridgeless graph has a nowhere-zero 6-flow. -/
def SixFlowTheorem : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsBridgeless → G.HasNowhereZeroFlow 6

/-- **Table 1.** The bounds on φ_c at edge-connectivity 4, 6 and 8. -/
def FlowsAtSmallConnectivity : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
    (G.IsEdgeConnected 4 → G.FlowNumberBelow (10 / 3)) ∧
    (G.IsEdgeConnected 6 → G.FlowNumberBelow (14 / 5)) ∧
    (G.IsEdgeConnected 8 → G.FlowNumberBelow (18 / 7))

/-- **Corollary 1.5.** Every planar graph of odd girth at least 4k + 3 has a homomorphism to the cycle of length 2k + 1.
Planar means that the graph can be drawn in ℝ² with continuous arcs that do not cross. -/
def PlanarHomomorphisms : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k → G.IsPlanar → OddGirthAtLeast G (4 * k + 3) →
    Nonempty (G →g SimpleGraph.cycleGraph (2 * k + 1))

/-! ## Boundaries prescribed modulo 1 -/

/-- **Theorem 3.1.** Give each edge `e` an interval of length `s e`. The functions with values in these intervals attain every
boundary modulo 1 if and only if the lengths satisfy the partition inequalities. -/
def BoundariesModuloOne : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E) (a s : E → ℝ), (∀ e, 0 ≤ s e) →
    (G.PartitionInequalities s ↔ ∀ y : V → ℝ, ∑ v, y v = 0 →
      ∃ h : E → ℝ, (∀ e, h e ∈ Set.Icc (a e) (a e + s e)) ∧ ∀ v, G.boundary h v ≡ y v [PMOD 1])

/-! ## Which bounds are sharp -/

/-- A connected edge-transitive graph has τ = |E| / (|V| - 1). -/
def StrengthOfEdgeTransitive : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nontrivial V] (G : Multigraph V E), G.IsConnected → G.IsEdgeTransitive →
    G.strength = Fintype.card E / (Fintype.card V - 1)

/-- The Petersen graph has τ = 5/3 and φ_c = 5, so it attains the bound of Theorem 1.3. -/
def PetersenIsSharp : Prop := petersenGraph.strength = 5 / 3 ∧ petersenGraph.HasFlowNumber 5

/-- So does the complete graph on 2m vertices, with τ = m and φ_c = 2m / (m - 1). Since its edge-connectivity is
λ = 2m - 1, the strict bound of Theorem 1.4 cannot be lowered to 2 + 4 / (λ - 1). -/
def CompleteGraphsAreSharp : Prop :=
  ∀ m : ℕ, 2 ≤ m → (completeGraph (2 * m)).strength = m ∧ (completeGraph (2 * m)).HasFlowNumber (2 * m / (m - 1)) ∧
    IsGreatest {l | (completeGraph (2 * m)).IsEdgeConnected l} (2 * m - 1)

/-- The least edge-connectivity that forces φ_c < 3 is 6. -/
def LeastConnectivityBelowThree : Prop :=
  IsLeast {l | ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
    G.IsLoopless → G.IsEdgeConnected l → G.FlowNumberBelow 3} 6

/-- For `m ≥ 3`, Theorem 1.1 fails with `m - 1` trees, even for simple graphs with τ arbitrarily close to `m`. -/
def FewerTreesFail : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : Nontrivial V) (G : Multigraph V E),
    G.IsSimple ∧ G.HasDisjointSpanningTrees (m - 1) ∧ m - ε ≤ G.strength ∧
    ∃ α : V → ℤ, ∑ v, α v ≡ Fintype.card E [ZMOD m] ∧
      ¬∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.HasOutDegreesModulo m α

/-- Jaeger's circular flow conjecture is false for `k ≥ 3` (Han, Li, Wu and Zhang). -/
def JaegerConjectureFails : Prop := ∀ k ≥ 3, ¬ForcesOrientation (4 * k) (2 * k + 1)

/-- **For `k ≥ 5`, the least edge-connectivity that forces a modulo (2k + 1)-orientation is 4k + 2.** The lower bound is due to
Han, Li, Wu and Zhang. -/
def LeastConnectivity : Prop := ∀ k ≥ 5, IsLeast {l | ForcesOrientation l (2 * k + 1)} (4 * k + 2)

/-- The same for simple graphs, in the terms of Mathlib alone. -/
def LeastConnectivityOfSimpleGraphs : Prop :=
  ∀ k ≥ 5, IsLeast {l | ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsEdgeConnected l →
    ∃ D : Digraph V, D.toSimpleGraphInclusive = G ∧ (∀ u v, D.Adj u v → ¬D.Adj v u) ∧
      ∀ v, {w | D.Adj v w}.ncard ≡ {u | D.Adj u v}.ncard [MOD 2 * k + 1]} (4 * k + 2)

/-- For every modulus, the edge-connectivities that force an orientation are the same with and without parallel edges. -/
def SimpleGraphsSuffice : Prop :=
  ∀ l m : ℕ, ForcesOrientation l m ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsEdgeConnected l →
    ∃ D : Digraph V, D.toSimpleGraphInclusive = G ∧ (∀ u v, D.Adj u v → ¬D.Adj v u) ∧
      ∀ v, {w | D.Adj v w}.ncard ≡ {u | D.Adj u v}.ncard [MOD m]

/-- For `k ≥ 3`, the least odd-edge-connectivity that forces a modulo (2k + 1)-orientation is 4k + 3. -/
def LeastOddConnectivity : Prop :=
  ∀ k ≥ 3, IsLeast {l | Odd l ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
    G.IsLoopless → G.IsOddEdgeConnected l → G.HasModuloOrientation (2 * k + 1)} (4 * k + 3)

/-! ## The argument without the graph

A sum of sets is their Minkowski sum, so a sum of segments is a zonotope. -/

/-- **Theorem 7.1.** For every point `w` of the base polytope, the integer translates of the zonotope with the lengths `w` cover
the space. -/
def ZonotopesCover : Prop :=
  ∀ (N d : ℕ) (b : Fin N → Fin d → ℤ), ∀ w ∈ basePolytope b, CoversSpace (∑ i, segment ℝ 0 (w i • toReal (b i)))

/-- The closing remark of Section 7: the translates by the integer combinations of the vectors suffice. -/
def ZonotopesCoverWithGeneratedLattice : Prop :=
  ∀ (N d : ℕ) (b : Fin N → Fin d → ℤ), ∀ w ∈ basePolytope b,
    (∑ i, segment ℝ 0 (w i • toReal (b i))) + toReal '' Submodule.span ℤ (Set.range b) = Set.univ

/-- **Corollary 7.2.** If any `d` of `N` vectors in ℤ^d are linearly independent, their zonotope has covering radius at most
`d / N`: it still covers the space when it is shrunk by this factor. -/
def CoveringRadius : Prop :=
  ∀ (N d : ℕ) (b : Fin N → Fin d → ℤ), 1 ≤ d → d ≤ N → (∀ T : Finset (Fin N), #T = d → LinearIndepOn ℝ (toReal ∘ b) T) →
    CoversSpace ((d / N : ℝ) • ∑ i, segment ℝ 0 (toReal (b i)))

end CircularFlows
