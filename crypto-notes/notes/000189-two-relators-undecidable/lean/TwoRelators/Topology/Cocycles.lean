import TwoRelators.Topology.Faces

/-!
# The fundamental group of a complex, through its homomorphisms

A homomorphism from the edge-path groupoid of a complex to a group `G` is a cocycle: a labelling of the directed edges by
elements of `G` under which every triangle commutes. This is all that we need of the edge-path group.
-/

namespace TwoRelators.FiniteComplex

variable {G : Type} [Group G] (K : FiniteComplex) (c : ℕ → ℕ → G)

/-- Going from `u` to `w` within a face, one may as well stop at `v`. The three vertices need not be distinct. -/
def IsCocycle : Prop := ∀ u v w, {u, v, w} ∈ K.faces → c u v * c v w = c u w

/-- The label of each edge is the quotient of labels of its ends. -/
def IsCoboundary : Prop := ∃ b : ℕ → G, ∀ u v, {u, v} ∈ K.faces → c u v = (b u)⁻¹ * b v

/-- The edge-path group of each component is trivial: every cocycle, with values in any group, is a coboundary. -/
def HasTrivialEdgePathGroups : Prop := ∀ (G : Type) [Group G] (c : ℕ → ℕ → G), K.IsCocycle c → K.IsCoboundary c

variable {K}

open CategoryTheory in
/-- The same then holds with values in a connected groupoid. If the edges are labelled by arrows under which every triangle
commutes, then there are arrows from the vertices to a base point that commute with all the edges. -/
theorem HasTrivialEdgePathGroups.exists_cocone (simply : K.HasTrivialEdgePathGroups) {C : Type} [Groupoid.{0} C]
    {o : ℕ → C} {base : C} (p : ∀ v, o v ⟶ base) (e : ∀ u v, {u, v} ∈ K.faces → (o u ⟶ o v))
    (commutes : ∀ u v w, {u, v, w} ∈ K.faces → ∀ huv hvw huw, e u v huv ≫ e v w hvw = e u w huw) :
    ∃ q : ∀ v, o v ⟶ base, ∀ u v h, e u v h ≫ q v = q u := by
  classical
  let c (u v : ℕ) : base ⟶ base := if h : ({u, v} : Finset ℕ) ∈ K.faces then inv (p u) ≫ e u v h ≫ p v else 𝟙 _
  obtain ⟨b, hb⟩ : K.IsCoboundary c := simply _ c fun u v w h => by
    have huv : {u, v} ∈ K.faces := edge_mem_faces h (by simp) (by simp)
    have hvw : {v, w} ∈ K.faces := edge_mem_faces h (by simp) (by simp)
    have huw : {u, w} ∈ K.faces := edge_mem_faces h (by simp) (by simp)
    simp [c, huv, hvw, huw, ← commutes u v w h huv hvw huw]
  refine ⟨fun v => p v ≫ inv (b v), fun u v h => ?_⟩
  simpa [c, h] using p u ≫= hb u v h =≫ inv (b v)

end TwoRelators.FiniteComplex
