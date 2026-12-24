import Mathlib

/-!
# Benjamini–Schramm limits of graphs

These notions occur only in Corollary 6.2 and in the answer to Abért's question that follows it.
-/

noncomputable section

open Filter Topology

namespace Lueck

variable {V W : Type}

/-- The closed balls of radius `r` about `v` in `G` and about `w` in `B` are isomorphic as rooted graphs. Mathlib's
balls are open, so these are its balls of radius `r + 1`. -/
def SameBall (r : ℕ) (G : SimpleGraph V) (v : V) (B : SimpleGraph W) (w : W) : Prop :=
  ∃ e : G.induce (G.ball v (r + 1)) ≃g B.induce (B.ball w (r + 1)), e ⟨v, by simp⟩ = ⟨w, by simp⟩

/-- A simple graph on a finite nonempty set of vertices. -/
structure FiniteGraph where
  Vertex : Type
  [fintype : Fintype Vertex]
  [nonempty : Nonempty Vertex]
  graph : SimpleGraph Vertex

attribute [instance] FiniteGraph.fintype

/-- The fraction of the vertices of `G` whose ball of radius `r` looks like the one about `w` in `B`. -/
def FiniteGraph.frequency (G : FiniteGraph) (r : ℕ) (B : SimpleGraph W) (w : W) : ℝ :=
  (Nat.card {v // SameBall r G.graph v B w} : ℝ) / Nat.card G.Vertex

open Classical in
/-- The rank of the adjacency matrix over `F₂`, divided by the number of vertices. -/
def FiniteGraph.normalizedRank (G : FiniteGraph) : ℝ := ((G.graph.adjMatrix (ZMod 2)).rank : ℝ) / Nat.card G.Vertex

open Classical in
/-- One number bounds all the degrees in the sequence. -/
def BoundedDegree (G : ℕ → FiniteGraph) : Prop := ∃ Δ, ∀ n, (G n).graph.maxDegree ≤ Δ

/-- Both sequences converge in the sense of Benjamini and Schramm, and to the same limit: the frequency of every rooted
ball tends to the same number along both. -/
def SameLocalLimit (G G' : ℕ → FiniteGraph) : Prop :=
  ∀ (r : ℕ) (W : Type) (B : SimpleGraph W) (w : W), ∃ x : ℝ,
    Tendsto (fun n => (G n).frequency r B w) atTop (𝓝 x) ∧ Tendsto (fun n => (G' n).frequency r B w) atTop (𝓝 x)

/-! ## Graphs with an integer on every edge -/

/-- A finite graph with an integer on every edge. The integers on pairs that are not edges play no part. -/
structure WeightedGraph extends FiniteGraph where
  weight : Vertex → Vertex → ℤ
  weight_symm : ∀ v w, weight v w = weight w v

/-- The closed balls of radius `r` are isomorphic as rooted graphs, by a map that keeps the integer on every edge. -/
def SameWeightedBall (r : ℕ) (G : SimpleGraph V) (a : V → V → ℤ) (v : V) (B : SimpleGraph W) (b : W → W → ℤ) (w : W) :
    Prop :=
  ∃ e : G.induce (G.ball v (r + 1)) ≃g B.induce (B.ball w (r + 1)), e ⟨v, by simp⟩ = ⟨w, by simp⟩ ∧
    ∀ x y, G.Adj x.val y.val → b (e x).val (e y).val = a x.val y.val

/-- The fraction of the vertices of `G` whose ball of radius `r` looks like the one about `w` in `B`, integers
included. -/
def WeightedGraph.frequency (G : WeightedGraph) (r : ℕ) (B : SimpleGraph W) (b : W → W → ℤ) (w : W) : ℝ :=
  (Nat.card {v // SameWeightedBall r G.graph G.weight v B b w} : ℝ) / Nat.card G.Vertex

open Classical in
/-- The rank modulo `p` of the matrix that has the integers on the edges, divided by the number of vertices. -/
def WeightedGraph.normalizedRank (G : WeightedGraph) (p : ℕ) : ℝ :=
  ((Matrix.of fun v w => if G.graph.Adj v w then (G.weight v w : ZMod p) else 0).rank : ℝ) / Nat.card G.Vertex

/-- One number bounds all the integers in the sequence. If the degrees are bounded too, only finitely many balls of each
radius occur. -/
def BoundedWeight (G : ℕ → WeightedGraph) : Prop := ∃ C, ∀ n v w, |(G n).weight v w| ≤ C

/-- The frequency of every rooted ball with integers on its edges has a limit. -/
def ConvergesLocally (G : ℕ → WeightedGraph) : Prop :=
  ∀ (r : ℕ) (W : Type) (B : SimpleGraph W) (b : W → W → ℤ) (w : W), ∃ x : ℝ,
    Tendsto (fun n => (G n).frequency r B b w) atTop (𝓝 x)

end Lueck
