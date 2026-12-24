import TwoRelators.Definitions.Complexes

/-! # Faces, generated complexes and connectedness -/

namespace TwoRelators

variable {K : FiniteComplex} {s : Finset ℕ} {u v w : ℕ}

theorem nonempty_of_mem_faces (hs : s ∈ K.faces) : s.Nonempty := K.isRelLowerSet_faces.prop_of_mem hs

theorem triangle_mem_faces (hs : s ∈ K.faces) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : {u, v, w} ∈ K.faces :=
  K.isRelLowerSet_faces.mem_of_le hs (by simp [Finset.insert_subset_iff, hu, hv, hw]) (by simp)

theorem edge_mem_faces (hs : s ∈ K.faces) (hu : u ∈ s) (hv : v ∈ s) : {u, v} ∈ K.faces := by
  simpa using triangle_mem_faces hs hu hv hv

theorem vertex_mem_faces (hs : s ∈ K.faces) (hv : v ∈ s) : {v} ∈ K.faces := by simpa using edge_mem_faces hs hv hv

/-- The complex whose faces are the nonempty subsets of the members of `T`. -/
def generatedBy (T : Finset (Finset ℕ)) : FiniteComplex where
  faces := {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht, sub⟩ => ⟨hs, fun _ le hr => ⟨hr, t, ht, le.trans sub⟩⟩
  finite := (T.biUnion Finset.powerset).finite_toSet.subset fun _ h => by simpa using h.2

theorem mem_generatedBy {T : Finset (Finset ℕ)} : s ∈ (generatedBy T).faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t := .rfl

/-- One can go from the first vertex to the second along edges. -/
abbrev FiniteComplex.Reachable (K : FiniteComplex) : ℕ → ℕ → Prop := Relation.ReflTransGen fun u v => {u, v} ∈ K.faces

/-- `v₀` is a vertex, and every vertex can be reached from it. -/
structure FiniteComplex.IsConnectedTo (K : FiniteComplex) (v₀ : ℕ) : Prop where
  base : {v₀} ∈ K.faces
  reach : ∀ v, {v} ∈ K.faces → K.Reachable v₀ v

end TwoRelators
