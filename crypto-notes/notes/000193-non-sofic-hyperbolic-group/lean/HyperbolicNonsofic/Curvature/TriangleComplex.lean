import HyperbolicNonsofic.Definitions
import Shared.Algebra.Graphs.Walks

/-!
# Complexes of triangles with three types of vertices

Everything about curvature is proved for an arbitrary complex in which each triangle has one vertex of each type, and
the links have girths at least 8, 6 and 6. The types put the vertices of each triangle in a cyclic order, and so orient
the edges.
-/

namespace HyperbolicNonsofic

/-- `Tri u v w` says that `uvw` is a triangle, with its vertices in the cyclic order of their types. -/
structure TriangleComplex (V : Type) where
  type : V → Fin 3
  Tri : V → V → V → Prop
  tri_rotate : ∀ {u v w}, Tri u v w → Tri v w u
  type_succ : ∀ {u v w}, Tri u v w → type v = type u + 1
  exists_tri : ∀ u, ∃ v w, Tri u v w

namespace TriangleComplex

variable {V : Type} (Y : TriangleComplex V)

/-- There is an edge from `u` to `v`, oriented from one type to the next. -/
def Arc (u v : V) : Prop := ∃ w, Y.Tri u v w

/-- The 1-skeleton. -/
def graph : SimpleGraph V where
  Adj u v := Y.Arc u v ∨ Y.Arc v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v h => by
    obtain ⟨w, h⟩ := or_self_iff.1 h
    have := Y.type_succ h
    omega⟩

/-- The two vertices are equal or adjacent. -/
def Near (x y : V) : Prop := x = y ∨ Y.graph.Adj x y

/-- The link of `v` has no cycle of length 4. -/
def NoSquareAt (v : V) : Prop :=
  ∀ ⦃a₁ a₂ b₁ b₂⦄, Y.Tri v a₁ b₁ → Y.Tri v a₂ b₁ → Y.Tri v a₂ b₂ → Y.Tri v a₁ b₂ → a₁ = a₂ ∨ b₁ = b₂

/-- The link of `v` has no cycle of length 6. -/
def NoHexagonAt (v : V) : Prop :=
  ∀ ⦃a₁ a₂ a₃ b₁ b₂ b₃⦄,
    Y.Tri v a₁ b₁ → Y.Tri v a₂ b₁ → Y.Tri v a₂ b₂ → Y.Tri v a₃ b₂ → Y.Tri v a₃ b₃ → Y.Tri v a₁ b₃ →
    a₁ = a₂ ∨ a₂ = a₃ ∨ a₃ = a₁ ∨ b₁ = b₂ ∨ b₂ = b₃ ∨ b₃ = b₁

/-- The links, which are bipartite, have girth at least 6. This is the link condition for flat equilateral triangles. -/
def NonpositivelyCurved : Prop := ∀ v, Y.NoSquareAt v

/-- The links have girths at least 8, 6 and 6. This is the link condition for the hyperbolic triangle with angles π/4,
π/3 and π/3. -/
structure NegativelyCurved : Prop where
  nonpositive : Y.NonpositivelyCurved
  no_hexagon : ∀ v, Y.type v = 0 → Y.NoHexagonAt v

/-- The underlying simplicial complex. -/
def toSimplicial [DecidableEq V] : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ u v w, Y.Tri u v w ∧ s ⊆ {u, v, w}}
  isRelLowerSet_faces := fun _ ⟨nonempty, u, v, w, h, hs⟩ =>
    ⟨nonempty, fun _ ht nonempty => ⟨nonempty, u, v, w, h, ht.trans hs⟩⟩
  singleton_mem u := let ⟨v, w, h⟩ := Y.exists_tri u; ⟨by simp, u, v, w, h, by simp⟩

variable {Y} {u v w : V}

theorem Tri.rotate (h : Y.Tri u v w) : Y.Tri v w u := Y.tri_rotate h

theorem Tri.arc₁₂ (h : Y.Tri u v w) : Y.Arc u v := ⟨w, h⟩
theorem Tri.arc₂₃ (h : Y.Tri u v w) : Y.Arc v w := h.rotate.arc₁₂
theorem Tri.arc₃₁ (h : Y.Tri u v w) : Y.Arc w u := h.rotate.arc₂₃

theorem Arc.type_succ (h : Y.Arc u v) : Y.type v = Y.type u + 1 := h.elim fun _ => Y.type_succ

theorem Arc.adj (h : Y.Arc u v) : Y.graph.Adj u v := .inl h

theorem Arc.asymm (h : Y.Arc u v) : ¬ Y.Arc v u := fun h' => by
  have := h.type_succ
  have := h'.type_succ
  omega

theorem Arc.ne (h : Y.Arc u v) : u ≠ v := by rintro rfl; exact h.asymm h

theorem Near.symm (h : Y.Near u v) : Y.Near v u := h.imp Eq.symm Or.symm

theorem Tri.insert_mem_faces [DecidableEq V] (h : Y.Tri u v w) {a : V} {s : Finset V} (hs : insert a s ⊆ {u, v, w}) :
    insert a s ∈ Y.toSimplicial.faces := ⟨s.insert_nonempty a, u, v, w, h, hs⟩

end TriangleComplex

end HyperbolicNonsofic
