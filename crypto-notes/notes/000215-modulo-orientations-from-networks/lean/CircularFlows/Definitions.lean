import Mathlib
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.Algebra.Graphs.PlanarDefs

/-! # Definitions

A graph `G : Multigraph V E` is a pair of maps `G.tail G.head : E → V`, so it comes with a reference orientation, and the
same type serves for directed graphs. Parallel edges are allowed, and so are loops. From the shared library we also take `G.ends e`
(the unordered pair of ends), `G.cut S` (the edges with exactly one end in `S`), `G.restrict T` (the spanning subgraph with
the edges `T`), cycles and planarity. `G.toSimpleGraph` is the `SimpleGraph` of Mathlib with the same adjacencies. -/

noncomputable section

namespace CircularFlows
open CircularFlows -- Opening our own namespace lets us write `G.strength` for a graph of the shared library.
open Finset
open scoped Classical Function Pointwise

namespace Multigraph
variable {V E : Type} (G : Multigraph V E)

/-! ## Connectivity, spanning trees and strength -/

/-- There is a vertex, and there is a walk between every two vertices. -/
def IsConnected : Prop := G.toSimpleGraph.Connected

/-- The edges `T` connect all the vertices and contain no cycle. -/
def IsSpanningTree (T : Set E) : Prop := (G.restrict T).IsConnected ∧ (G.restrict T).IsAcyclic

/-- There are `m` edge-disjoint spanning trees. -/
def HasDisjointSpanningTrees (m : ℕ) : Prop :=
  ∃ T : Fin m → Set E, (∀ i, G.IsSpanningTree (T i)) ∧ Pairwise (Disjoint on T)

/-- The graph fractionally packs `t` spanning trees: some trees have nonnegative weights that add up to `t`, and to at most 1
on each edge. -/
def PacksFractionally (t : ℝ) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Set E) (x : Fin n → ℝ),
    (∀ i, G.IsSpanningTree (T i)) ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = t ∧ ∀ e, ∑ i with e ∈ T i, x i ≤ 1

/-- Every edge is taken to every other by an automorphism, which permutes the vertices by `σ` and the edges by `π`. -/
def IsEdgeTransitive : Prop :=
  ∀ a b, ∃ (σ : Equiv.Perm V) (π : Equiv.Perm E), (∀ e, G.ends (π e) = (G.ends e).map σ) ∧ π a = b

variable [Fintype E]

/-- The cut of every nonempty proper set of vertices has at least `l` edges. -/
def IsEdgeConnected (l : ℕ) : Prop := ∀ S : Finset V, ∀ u ∈ S, ∀ v ∉ S, l ≤ #(G.cut S)

/-- Every cut with an odd number of edges has at least `l` edges. -/
def IsOddEdgeConnected (l : ℕ) : Prop := ∀ S : Finset V, Odd #(G.cut S) → l ≤ #(G.cut S)

/-- No cut consists of a single edge. -/
def IsBridgeless : Prop := ∀ S : Finset V, #(G.cut S) ≠ 1

/-- δ(P), the edges between different parts, where `part v` is the part that contains `v`. -/
def crossing {ι : Type} (part : V → ι) : Finset E := {e | part (G.tail e) ≠ part (G.head e)}

/-- The strength τ(G), or fractional spanning tree packing number: the least value of |δ(P)| / (|P| - 1) over the partitions
into at least two parts. It is meant for graphs with at least two vertices, and is `0` for the others. -/
def strength [Fintype V] : ℝ :=
  sInf {x | ∃ P : Finpartition (univ : Finset V), 2 ≤ #P.parts ∧ x = #(G.crossing P.part) / (#P.parts - 1 : ℝ)}

/-- The partition inequalities for the lengths `s`: every partition has s(δ(P)) ≥ |P| - 1. -/
def PartitionInequalities [Fintype V] (s : E → ℝ) : Prop :=
  ∀ P : Finpartition (univ : Finset V), (#P.parts - 1 : ℝ) ≤ ∑ e ∈ G.crossing P.part, s e

/-! ## Orientations -/

/-- The directed graph `D` is an orientation of `G`: each edge has the same two ends, in either order. -/
def IsOrientationOf (D G : Multigraph V E) : Prop := ∀ e, D.ends e = G.ends e

/-- The number of edges directed out of `v`. -/
def outDegree (D : Multigraph V E) (v : V) : ℕ := #{e | D.tail e = v}

/-- The number of edges directed into `v`. -/
def inDegree (D : Multigraph V E) (v : V) : ℕ := #{e | D.head e = v}

/-- There is a directed walk from every vertex to every other. -/
def IsStronglyConnected (D : Multigraph V E) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun x y => ∃ e, D.tail e = x ∧ D.head e = y) u v

/-- The out-degree of each vertex `v` is congruent to `α v` modulo `m`. -/
def HasOutDegreesModulo (D : Multigraph V E) (m : ℕ) (α : V → ℤ) : Prop := ∀ v, D.outDegree v ≡ α v [ZMOD m]

/-- The out-degree of each vertex is congruent to its in-degree modulo `m`. -/
def IsBalancedModulo (D : Multigraph V E) (m : ℕ) : Prop := ∀ v, D.outDegree v ≡ D.inDegree v [ZMOD m]

/-- The graph has a modulo `m`-orientation. -/
def HasModuloOrientation (m : ℕ) : Prop := ∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.IsBalancedModulo m

/-! ## Flows -/

/-- The boundary ∂f at `v`: the sum of `f` over the edges that leave `v`, minus the sum over the edges that enter it. -/
def boundary {K : Type} [AddCommGroup K] (f : E → K) (v : V) : K :=
  ∑ e with G.tail e = v, f e - ∑ e with G.head e = v, f e

/-- A flow has no net outflow at any vertex. -/
def IsFlow {K : Type} [AddCommGroup K] (f : E → K) : Prop := ∀ v, G.boundary f v = 0

/-- There is a circular `r`-flow. In terms of the circular flow number, φ_c(G) ≤ r. -/
def HasCircularFlow (r : ℝ) : Prop := 2 ≤ r ∧ ∃ f : E → ℝ, G.IsFlow f ∧ ∀ e, 1 ≤ |f e| ∧ |f e| ≤ r - 1

/-- φ_c(G) < x. -/
def FlowNumberBelow (x : ℝ) : Prop := ∃ r < x, G.HasCircularFlow r

/-- φ_c(G) = x. -/
def HasFlowNumber (x : ℝ) : Prop := IsLeast {r | G.HasCircularFlow r} x

/-- There is a nowhere-zero `r`-flow. -/
def HasNowhereZeroFlow (r : ℕ) : Prop := ∃ f : E → ℤ, G.IsFlow f ∧ ∀ e, f e ≠ 0 ∧ |f e| < r

end Multigraph

/-- Every loopless `l`-edge-connected graph has a modulo `m`-orientation. -/
def ForcesOrientation (l m : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsLoopless → G.IsEdgeConnected l → G.HasModuloOrientation m

/-! ## Particular graphs, and odd girth -/

/-- The complete graph on `n` vertices, with each edge directed from its smaller end to its larger. -/
def completeGraph (n : ℕ) : Multigraph (Fin n) {p : Fin n × Fin n // p.1 < p.2} where
  tail p := p.1.1
  head p := p.1.2

/-- The Petersen graph: an outer pentagon, five spokes, and an inner pentagram. -/
def petersenGraph : Multigraph (Fin 10) (Fin 15) where
  tail := ![0, 1, 2, 3, 4,  0, 1, 2, 3, 4,  5, 6, 7, 8, 9]
  head := ![1, 2, 3, 4, 0,  5, 6, 7, 8, 9,  7, 8, 9, 5, 6]

/-- Every cycle of odd length has length at least `g`. -/
def OddGirthAtLeast {V : Type} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → Odd p.length → g ≤ p.length

/-! ## Bases and coverings

The integer vectors `b i` are indexed by `ι`, and their coordinates by `κ`. -/

variable {ι κ : Type}

/-- An integer vector, as a real vector. -/
def toReal (z : κ → ℤ) : κ → ℝ := fun j => z j

/-- The vectors with indices in `T` form a basis of the real space. -/
def IsBasis (b : ι → κ → ℤ) (T : Finset ι) : Prop :=
  LinearIndepOn ℝ (toReal ∘ b) T ∧ Submodule.span ℝ (toReal ∘ b '' T) = ⊤

/-- The convex hull of the indicator vectors of the bases. It is empty unless the vectors span the space. -/
def basePolytope (b : ι → κ → ℤ) : Set (ι → ℝ) := convexHull ℝ {w | ∃ T, IsBasis b T ∧ w = Set.indicator T 1}

/-- The translates of `K` by the integer vectors cover the space. -/
def CoversSpace (K : Set (κ → ℝ)) : Prop := K + Set.range toReal = Set.univ

end CircularFlows
