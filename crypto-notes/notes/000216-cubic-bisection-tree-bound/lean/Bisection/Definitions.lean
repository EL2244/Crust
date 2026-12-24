import Mathlib
import Shared.Algebra.Graphs.MultigraphDefs

/-! # Bisections, the cubic tree and local rules

Multigraphs come from the shared library. A `Multigraph V E` may have loops and parallel edges, a loop counts twice in
the degree, and `G.cut S` is the set of edges with exactly one end in `S`. Everything else rests on Mathlib, where
`P.real A` is the probability of the event `A`, and `DependsOn f s` says that `f` depends only on the variables with
indices in `s`. The two colors are `true` (red, the paper's 1) and `false` (blue, the paper's -1). -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Bisection

/-- The vertices of `G` can be split into two equal halves with at most `k` edges between them: `bw(G) ≤ k`. -/
def HasBisection {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) (k : ℝ) : Prop :=
  ∃ S : Finset V, 2 * #S = Fintype.card V ∧ (#(G.cut S) : ℝ) ≤ k

/-! ## Independent variables -/

/-- Independent standard Gaussians, one for each element of `ι`. -/
def gaussians (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

/-- Independent variables that are uniform in (0, 1), one for each element of a finite type. -/
def uniforms (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ioo 0 1)

/-! ## The infinite cubic tree -/

/-- The vertices of the tree are the words over three letters in which no letter occurs twice in a row. -/
structure Vertex where
  word : List (Fin 3)
  reduced : word.IsChain (· ≠ ·)

/-- Two words are adjacent if one of them is the other with a letter put in front. The statement `TreeIsCubicTree` says
that this is a tree with three edges at each vertex. -/
def tree : SimpleGraph Vertex := .fromRel fun u v => ∃ i, v.word = i :: u.word

/-- A vertex of the tree. -/
def root : Vertex := ⟨[], .nil⟩

/-- A neighbor of `root`. -/
def root' : Vertex := ⟨[0], .singleton 0⟩

/-- The places that carry a Gaussian variable: the vertices and the arcs. An arc `a` leads from a vertex `a.fst`
to a neighbor `a.snd`. -/
inductive Site
  | vertex (v : Vertex)
  | arc (a : tree.Dart)

/-- A vertex owns its own variable and those on the arcs that leave it. -/
def Site.owner : Site → Vertex
  | vertex v => v
  | arc a => a.fst

/-- An automorphism of the tree permutes the sites. -/
def Site.map (γ : tree ≃g tree) : Site → Site
  | vertex v => vertex (γ v)
  | arc a => arc (γ.toHom.mapDart a)

/-! ## Local rules (Definition 6.1) -/

/-- A rule colors the vertices of the tree, given a real number at each site. -/
abbrev Rule := (Site → ℝ) → Vertex → Bool

/-- A local rule of radius `R` is Borel measurable and commutes with all automorphisms of the tree, and the color of `v`
depends only on the variables that the vertices within distance `R` of `v` own. -/
structure IsLocalRule (R : ℕ) (col : Rule) : Prop where
  measurable : Measurable col
  commutes : ∀ (γ : tree ≃g tree) Z v, col (Z ∘ Site.map γ) v = col Z (γ v)
  dependsOn : ∀ v, DependsOn (col · v) {s | tree.dist v s.owner ≤ R}

/-- The probability that a vertex is red. For a local rule it is the same at all vertices (`SameEverywhere`). -/
def redProbability (col : Rule) : ℝ := (gaussians Site).real {Z | col Z root = true}

/-- The probability that the ends of an edge have different colors. For a local rule it is the same on all edges. -/
def cutProbability (col : Rule) : ℝ := (gaussians Site).real {Z | col Z root ≠ col Z root'}

/-- How far the probability of each color is from one half. -/
def bias (col : Rule) : ℝ := |redProbability col - 1 / 2|

/-! ## The two rules of Section 2 -/

/-- The field (2.1): a weighted sum of the Gaussians at the vertices within distance `R` of `v`. -/
def wave (R : ℕ) (Z : Site → ℝ) (v : Vertex) : ℝ :=
  ∑ᶠ u, if tree.dist v u ≤ R then (√2)⁻¹ ^ tree.dist v u * Z (.vertex u) else 0

/-- Lyons's rule colors a vertex by the sign of the field. -/
def lyonsRule (R : ℕ) : Rule := fun Z v => 0 ≤ wave R Z v

/-- The majority rule colors the edge `uv` by the sign of the sum of the fields at `u` and `v`, and gives each vertex
the color of the majority of its three edges. -/
def majorityRule (R : ℕ) : Rule := fun Z v => 2 ≤ {u | tree.Adj v u ∧ 0 ≤ wave R Z u + wave R Z v}.ncard

/-! ## Stars and pairs (Appendix A) -/

/-- In the coloring `c`, the vertex `v` has exactly one neighbor of the other color. -/
def IsBoundary (c : Vertex → Bool) (v : Vertex) : Prop := ∃! u, tree.Adj v u ∧ c u ≠ c v

/-- A vertex together with its three neighbors. -/
def starAt (v : Vertex) : Set Vertex := insert v (tree.neighborSet v)

/-- The pairs and the stars of the coloring `c`. -/
inductive IsCluster (c : Vertex → Bool) : Set Vertex → Prop
  | pair {u v} : tree.Adj u v → c u = c v → IsBoundary c u → IsBoundary c v → IsCluster c {u, v}
  | star {v} : (∀ u, tree.Adj v u → c u = c v ∧ IsBoundary c u) → IsCluster c (starAt v)

/-- A way to select some stars and pairs of the rule `col`, with one further variable at each vertex. The rule itself
reads `Z ∘ .inl`. The selection is measurable and commutes with all automorphisms, and the selected sets that contain `v`
depend only on the variables within distance `R` of `v`. -/
structure IsSelection (R : ℕ) (col : Rule) (Selected : (Site ⊕ Vertex → ℝ) → Set Vertex → Prop) : Prop where
  isCluster : ∀ Z K, Selected Z K → IsCluster (col (Z ∘ .inl)) K
  measurable : ∀ K, MeasurableSet {Z | Selected Z K}
  commutes : ∀ (γ : tree ≃g tree) Z K, Selected (Z ∘ Sum.map (Site.map γ) γ) K ↔ Selected Z (γ '' K)
  dependsOn : ∀ K, ∀ v ∈ K, DependsOn (Selected · K) {s | tree.dist v (s.elim Site.owner id) ≤ R}

end Bisection
