import PolyhedronDiameter.DistanceLayers

/-!
# Abstractions of polyhedra (Corollary 9.3)

A family of sets generates the complex of their subsets. In this way connected layer families and locally connected graphs
give layer systems.
-/

namespace PolyhedronDiameter
open Finset

/-- **Corollary 9.3(a).** -/
theorem connected_layer_family_bound : ConnectedLayerFamilyBound := by
  intro d n ℒ family
  let below (L : Family (Fin n)) : Family (Fin n) := L.biUnion powerset
  have mem {L T} : T ∈ below L ↔ ∃ A ∈ L, T ⊆ A := by simp [below]
  have member {L T} (h : Maximal (· ∈ below L) T) : T ∈ L := by
    obtain ⟨A, hA, le⟩ := mem.1 h.1
    exact h.eq_of_le (mem.2 ⟨A, hA, Subset.rfl⟩) le ▸ hA
  have system : IsLayerSystem (ℒ.map below) := by
    refine ⟨⟨fun _ term => ?_, fun _ _ _ three T hT => ?_⟩,
      List.pairwise_map.2 (family.disjoint.imp fun disjoint T h h' => disjoint_left.1 disjoint (member h) (member h'))⟩
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 term
      exact ⟨mem.2 (Exists.imp (fun A hA => ⟨hA, empty_subset A⟩) (family.nonempty L hL)),
        fun _ _ le hT => mem.2 ((mem.1 hT).imp fun _ h => ⟨h.1, le.trans h.2⟩)⟩
    · obtain ⟨L, L', L'', order, rfl, rfl, rfl⟩ := three_of_map three
      obtain ⟨A, hA, inA⟩ := mem.1 (mem_inter.1 hT).1
      obtain ⟨C, hC, inC⟩ := mem.1 (mem_inter.1 hT).2
      obtain ⟨B, hB, inB⟩ := family.between L L' L'' order A hA C hC
      exact mem.2 ⟨B, hB, (subset_inter inA inC).trans inB⟩
  rw [← List.length_map below]
  refine system.length_le (fun T hT => ?_) ((card_le_univ _).trans_eq (Fintype.card_fin n))
  obtain ⟨_, term, face⟩ := mem_unionOf.1 hT
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 term
  obtain ⟨A, hA, le⟩ := mem.1 face
  exact (card_le_card le).trans_eq (family.card_eq L hL A hA)

/-- **Corollary 9.3(b).** Label each vertex by its subsets. -/
theorem set_graph_bound : SetGraphBound := by
  intro d n X G small connected
  have whole {A T : Finset (Fin n)} (h : Maximal (· ∈ A.powerset) T) : A = T :=
    h.eq_of_ge (mem_powerset_self A) (mem_powerset.1 h.1)
  refine IsLabeling.ediam_lt (label := fun v => v.1.powerset) ?_ (Fintype.card_fin n).le
  exact {
    isComplex v := ⟨empty_mem_powerset _, fun _ _ le hT => mem_powerset.2 (le.trans (mem_powerset.1 hT))⟩
    rank v T hT := (card_le_card (mem_powerset.1 hT)).trans (small v v.2)
    connected hu hv := (connected _ _).imp fun _ inside w hw =>
      mem_powerset.2 ((subset_inter (mem_powerset.1 hu) (mem_powerset.1 hv)).trans (inside w hw))
    determines hu hv := Subtype.ext ((whole hu).trans (whole hv).symm) }

theorem normal_complex_bound : NormalComplexBound := fun d n _ _ pure normal =>
  set_graph_bound d n _ _ (fun T hT => (pure T hT).le) normal

end PolyhedronDiameter
