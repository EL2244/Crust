import Mathlib

/-!
# Simplicial complexes, their models and their covers

The folder `Topology` proves the textbook facts that the fundamental group, the covers and the singular homology of a
polyhedron can be read off from its list of faces. This file has the terms in which they are stated. All that the proofs
use of the polyhedron is that it is a `Model` of the complex.
-/

namespace Lueck

variable {V : Type} (K : AbstractSimplicialComplex V)

/-- The vertices in `t` lie in one face. -/
def Spans (t : Set V) : Prop := ∃ s ∈ K, t ⊆ s

variable {K} in
theorem Spans.mono {t t' : Set V} (h : Spans K t) (le : t' ⊆ t) : Spans K t' :=
  let ⟨s, hs, sub⟩ := h
  ⟨s, hs, le.trans sub⟩

/-- The space `X` is put together in the pattern of `K`. Every point is close to a face, its carrier, and the points
whose carriers lie in a given face form a contractible open set. -/
structure Model (X : Type) [TopologicalSpace X] where
  carrier : X → Finset V
  carrier_mem : ∀ x, carrier x ∈ K
  isOpen : ∀ s ∈ K, IsOpen {x | carrier x ⊆ s}
  contractible : ∀ s ∈ K, ContractibleSpace {x | carrier x ⊆ s}

/-- Labels on the edges whose product around every triangle is trivial. -/
structure Cocycle (G : Type) [Group G] where
  label : V → V → G
  mul_label : ∀ {u v w}, Spans K {u, v, w} → label u v * label v w = label u w

namespace Cocycle

variable {K} {Γ Q : Type} [Group Γ] [Group Q] (ℓ : Cocycle K Γ)

theorem label_mul_label {s : Finset V} {u v w : V} (hs : s ∈ K) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    ℓ.label u v * ℓ.label v w = ℓ.label u w :=
  ℓ.mul_label ⟨s, hs, by simp [Set.insert_subset_iff, *]⟩

@[simp] theorem label_self (v : V) : ℓ.label v v = 1 :=
  mul_eq_left.1 (ℓ.mul_label (u := v) ⟨{v}, K.singleton_mem v, by simp⟩)

theorem inv_label {u v : V} (h : Spans K {u, v}) : (ℓ.label u v)⁻¹ = ℓ.label v u :=
  inv_eq_of_mul_eq_one_right ((ℓ.mul_label (h.mono (by simp [Set.insert_subset_iff]))).trans (ℓ.label_self u))

/-- Applies a homomorphism to the labels. -/
@[simps] def map (φ : Γ →* Q) : Cocycle K Q where
  label u v := φ (ℓ.label u v)
  mul_label h := by rw [← map_mul, ℓ.mul_label h]

/-- The cover with sheets `Γ`, in which an edge with the label `γ` leads from the sheet `g` to the sheet `g * γ`. -/
def cover : AbstractSimplicialComplex (Γ × V) where
  faces := {s | s.Nonempty ∧ Spans K (Prod.snd '' (s : Set (Γ × V))) ∧ ∀ x ∈ s, ∀ y ∈ s, x.1 * ℓ.label x.2 y.2 = y.1}
  isRelLowerSet_faces := fun _ ⟨nonempty, spans, sheets⟩ => ⟨nonempty, fun _ le nonempty =>
    ⟨nonempty, spans.mono (Set.image_mono (Finset.coe_subset.2 le)), fun x hx y hy => sheets x (le hx) y (le hy)⟩⟩
  singleton_mem x := by
    have vertex : Spans K {x.2} := ⟨{x.2}, K.singleton_mem _, by simp⟩
    simp [vertex, -Prod.forall]

/-- The labels present `Γ` as the edge-path group of the complex. The vertex `o` is joined to all the others, so its
edges form a spanning tree. The group has a generator for each edge, trivial on that tree, and a relator for each
triangle. -/
structure Presents (o : V) : Prop where
  adjacent : ∀ v, Spans K {o, v}
  tree : ∀ v, ℓ.label o v = 1
  generates : Subgroup.closure {γ | ∃ u v, Spans K {u, v} ∧ ℓ.label u v = γ} = ⊤
  universal : ∀ (G : Type) [Group G] (c : Cocycle K G), (∀ v, c.label o v = 1) →
    ∃ φ : Γ →* G, ∀ u v, Spans K {u, v} → φ (ℓ.label u v) = c.label u v

end Cocycle

end Lueck
