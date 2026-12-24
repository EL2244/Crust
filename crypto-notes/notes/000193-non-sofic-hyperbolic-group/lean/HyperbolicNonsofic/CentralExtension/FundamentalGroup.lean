import HyperbolicNonsofic.Complex
import HyperbolicNonsofic.Curvature.UniversalCover

/-!
# The presentation of `Λ`

The presentations of `Λ` and `E` name an edge by a coset, and the lemmas on curvature name it by its two ends. Since an
edge is determined by its ends, labels pass freely from one naming to the other.
-/

noncomputable section

namespace HyperbolicNonsofic

open TriangleComplex

variable {Γ : Type} {T : SimpleGraph Vertex}

def Edge.ends (e : Edge) : Vertex × Vertex := (e.start, e.stop)

theorem ends_edge (g : G) (i : Fin 3) : (edge g i).ends = (vertex g (i - 1), vertex g i) :=
  Prod.ext_iff.2 (start_stop g i)

theorem Edge.ends_injective : Edge.ends.Injective :=
  edge_surjective.forall₂.2 fun (g, i) (h, j) e =>
    edge_eq_edge_iff_ends.2 (Prod.ext_iff.1 ((ends_edge g i).symm.trans (e.trans (ends_edge h j))))

/-- Labels on pairs of vertices, as labels on cosets. -/
def onCosets (c : Vertex → Vertex → Γ) (e : Edge) : Γ := c e.start e.stop

theorem onCosets_edge (c : Vertex → Vertex → Γ) (g : G) (i : Fin 3) :
    onCosets c (edge g i) = c (vertex g (i - 1)) (vertex g i) := by simp only [onCosets, start_stop]

variable [Group Γ]

/-- Labels on cosets, as labels on pairs of vertices. -/
def onPairs (γ : Edge → Γ) (u v : Vertex) : Γ := Edge.ends.extend γ 1 (u, v)

theorem onPairs_vertex (γ : Edge → Γ) (g : G) (i j : Fin 3) (h : i = j - 1) :
    onPairs γ (vertex g i) (vertex g j) = γ (edge g j) := by
  rw [onPairs, h, ← ends_edge, Edge.ends_injective.extend_apply]

theorem tri_boundary (g : G) (i : Fin 3) : cosetComplex.Tri (vertex g (i - 1)) (vertex g i) (vertex g (i + 1)) :=
  ⟨g, i, rfl, rfl, rfl⟩

theorem onCosets_tree {c : Vertex → Vertex → Γ} (trivial : cosetComplex.TrivialOn T c) {g : G} {i : Fin 3}
    (adj : T.Adj (vertex g (i - 1)) (vertex g i)) : onCosets c (edge g i) = 1 :=
  (onCosets_edge ..).trans (trivial (tri_boundary g i).arc₁₂ adj)

theorem onCosets_around (c : Vertex → Vertex → Γ) (g : G) :
    onCosets c (edge g 0) * onCosets c (edge g 1) * onCosets c (edge g 2) =
      c (vertex g 2) (vertex g 0) * c (vertex g 0) (vertex g 1) * c (vertex g 1) (vertex g 2) := by
  simp only [onCosets_edge]; rfl

theorem Λ.tree {g : G} {i : Fin 3} (adj : T.Adj (vertex g (i - 1)) (vertex g i)) : (.of (edge g i) : Λ T) = 1 :=
  PresentedGroup.one_of_mem (Λ.Relator.tree g i adj)

theorem Λ.triangle (g : G) : (.of (edge g 0) * .of (edge g 1) * .of (edge g 2) : Λ T) = 1 :=
  PresentedGroup.one_of_mem (rels := {r | Λ.Relator T r}) (Λ.Relator.triangle g)

/-- The generators and relations of `Λ`, in the form that the lemmas on curvature take. -/
def IsSpanningTree.presentation (hT : IsSpanningTree T) : cosetComplex.Presentation T (Λ T) where
  γ := onPairs .of
  spanning := skeleton_X ▸ hT.1
  isTree := hT.2
  isCocycle := by
    rintro _ _ _ ⟨g, i, rfl, rfl, rfl⟩
    have rotate {a b c : Λ T} (h : a * b * c = 1) : b * c * a = 1 := by rwa [mul_assoc, mul_eq_one_comm] at h
    rw [onPairs_vertex _ _ _ _ rfl, onPairs_vertex _ _ _ _ (by omega), onPairs_vertex _ _ _ _ (by omega)]
    fin_cases i
    exacts [Λ.triangle g, rotate (Λ.triangle g), rotate (rotate (Λ.triangle g))]
  trivialOn := by
    rintro _ _ ⟨_, g, i, rfl, rfl, -⟩ adj
    rw [onPairs_vertex _ _ _ _ rfl, Λ.tree adj]
  generates H h := PresentedGroup.generated_by _ H <| edge_surjective.forall.2 fun (g, i) => by
    simpa [onPairs_vertex] using h _ _ (tri_boundary g i).arc₁₂
  exists_hom {Γ} _ {c} cocycle trivial := by
    refine ⟨PresentedGroup.toGroup (f := onCosets c) ?_, ?_⟩
    · rintro _ (⟨g, i, adj⟩ | g)
      · simpa using onCosets_tree trivial adj
      · simp only [map_mul, FreeGroup.lift_apply_of, onCosets_around]
        exact cocycle (tri_boundary g 0)
    · rintro _ _ ⟨_, g, i, rfl, rfl, -⟩
      rw [onPairs_vertex _ _ _ _ rfl, PresentedGroup.toGroup.of, onCosets_edge]

end HyperbolicNonsofic
