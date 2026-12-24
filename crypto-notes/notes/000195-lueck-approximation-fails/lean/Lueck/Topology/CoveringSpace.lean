import Lueck.Topology.Complexes

/-!
# The covering space of a cocycle

Above the neighbourhood of each face we put one copy of it for each element of the group, and the labels say how the
copies are glued. The result is a covering space, and a model of the covering complex.
-/

noncomputable section

namespace Lueck

variable {V X Q : Type} {K : AbstractSimplicialComplex V} [TopologicalSpace X] [Group Q] {s : Finset V} {u : V}

namespace Model

variable (m : Model K X) (c : Cocycle K Q)

/-- The neighbourhood of the face `s`. -/
abbrev near (s : Finset V) : Set X := {x | m.carrier x ⊆ s}

/-- A vertex of the carrier. -/
def vertex (x : X) : V := (K.isRelLowerSet_faces (m.carrier_mem x)).1.choose

theorem vertex_mem (x : X) : m.vertex x ∈ m.carrier x := Exists.choose_spec _

variable [TopologicalSpace Q] [DiscreteTopology Q]

/-- There is a chart for each face `s` and each vertex `u` of it. It names a sheet by its point above `u`. So the point
`⟨x, g⟩` of the total space is the lift of `x` whose `vertex` lies on the sheet `g`. -/
def bundle : FiberBundleCore {i : Finset V × V // i.1 ∈ K ∧ i.2 ∈ i.1} X Q where
  baseSet i := m.near i.1.1
  isOpen_baseSet i := m.isOpen _ i.2.1
  indexAt x := ⟨(m.carrier x, m.vertex x), m.carrier_mem x, m.vertex_mem x⟩
  mem_baseSet_at _ := Finset.Subset.refl _
  coordChange i j x g := g * (c.label i.1.2 (m.vertex x) / c.label j.1.2 (m.vertex x))
  coordChange_self := by simp
  coordChange_comp := by simp [mul_assoc]
  continuousOn_coordChange i j := by
    rintro ⟨x, g⟩ ⟨⟨hi, hj⟩, -⟩
    refine (continuousAt_snd.mul (.fst'' (f := fun x => c.label i.1.2 (m.vertex x) / c.label j.1.2 (m.vertex x))
      (tendsto_nhds_of_eventually_eq ?_))).continuousWithinAt
    filter_upwards [(m.isOpen _ (m.carrier_mem x)).mem_nhds (Finset.Subset.refl _)] with y hy
    rw [← c.label_mul_label i.2.1 i.2.2 (hi (m.vertex_mem x)) (hi (hy (m.vertex_mem y))),
      ← c.label_mul_label j.2.1 j.2.2 (hj (m.vertex_mem x)) (hj (hy (m.vertex_mem y))), mul_div_mul_right_eq_div]

theorem isCoveringMap : IsCoveringMap (m.bundle c).proj := FiberBundle.isCoveringMap

/-- The lift of `x` that lies near the vertex `(g, u)` of the covering complex. -/
def lift (g : Q) (u : V) (x : X) : (m.bundle c).TotalSpace := ⟨x, g * c.label u (m.vertex x)⟩

theorem isOpenEmbedding_lift (g : Q) (hs : s ∈ K) (hu : u ∈ s) :
    Topology.IsOpenEmbedding fun x : m.near s => m.lift c g u x := by
  let chart := ((m.bundle c).localTriv ⟨(s, u), hs, hu⟩).toOpenPartialHomeomorph
  have same (x : X) : chart.symm (x, g) = m.lift c g u x := congrArg (Bundle.TotalSpace.mk x) <|
    show g * (_ / c.label (m.vertex x) _) = g * _ by rw [c.label_self, div_one]
  refine (m.isCoveringMap c).isLocalHomeomorph.isOpenEmbedding_of_comp (m.isOpen s hs).isOpenEmbedding_subtypeVal ?_
  simp only [← same]
  exact chart.continuousOn_symm.comp_continuous (by fun_prop) fun x => ⟨x.2, trivial⟩

/-- The carrier of a point of the covering space is a lift of the carrier of its image. -/
def liftedCarrier (e : (m.bundle c).TotalSpace) : Finset (Q × V) :=
  (m.carrier e.proj).map ⟨fun v => ((show Q from e.snd) * c.label (m.vertex e.proj) v, v), fun _ _ => congrArg Prod.snd⟩

/-- The neighbourhood of a lifted face is a copy of the neighbourhood of the face. -/
theorem exists_eq_range_lift {t : Finset (Q × V)} (ht : t ∈ c.cover) :
    ∃ g, ∃ s ∈ K, ∃ u ∈ s, {e | m.liftedCarrier c e ⊆ t} = Set.range fun x : m.near s => m.lift c g u x := by
  classical
  obtain ⟨⟨⟨g, u⟩, mem⟩, ⟨s', hs', sub⟩, sheets⟩ := ht
  let s := t.image Prod.snd
  have hu : u ∈ s := Finset.mem_image_of_mem _ mem
  have hs : s ∈ K := (K.isRelLowerSet_faces hs').2 (by rwa [← Finset.coe_image, Finset.coe_subset] at sub) ⟨u, hu⟩
  have mem_t (h : Q) (v : V) : (h, v) ∈ t ↔ v ∈ s ∧ g * c.label u v = h := by
    refine ⟨fun hv => ⟨Finset.mem_image_of_mem _ hv, sheets _ mem _ hv⟩, ?_⟩
    rintro ⟨hv, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    rwa [sheets _ mem _ hy]
  refine ⟨g, s, hs, u, hu, Set.ext fun e => ⟨fun he => ?_, ?_⟩⟩
  · have each (v : V) (hv : v ∈ m.carrier e.proj) := (mem_t _ v).1 (he (Finset.mem_map_of_mem _ hv))
    refine ⟨⟨e.proj, fun v hv => (each v hv).1⟩, congrArg (Bundle.TotalSpace.mk e.proj) ?_⟩
    exact (each _ (m.vertex_mem _)).2.trans (mul_eq_left.2 (c.label_self _))
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine Finset.forall_mem_map.2 fun v hv => (mem_t _ v).2 ⟨hx hv, ?_⟩
    rw [← c.label_mul_label hs hu (hx (m.vertex_mem x)) (hx hv), ← mul_assoc]
    rfl

/-- **The covering space is a model of the covering complex.** -/
def cover : Model c.cover (m.bundle c).TotalSpace where
  carrier := m.liftedCarrier c
  carrier_mem e := by
    refine ⟨Finset.Nonempty.map ⟨_, m.vertex_mem _⟩, ⟨_, m.carrier_mem e.proj, ?_⟩, ?_⟩
    · exact Set.image_subset_iff.2 (Finset.forall_mem_map.2 fun _ => id)
    · exact Finset.forall_mem_map.2 fun u hu => Finset.forall_mem_map.2 fun v hv =>
        (mul_assoc ..).trans (congrArg _ (c.label_mul_label (m.carrier_mem _) (m.vertex_mem _) hu hv))
  isOpen t ht := by
    obtain ⟨g, s, hs, u, hu, same⟩ := m.exists_eq_range_lift c ht
    exact same ▸ (m.isOpenEmbedding_lift c g hs hu).isOpen_range
  contractible t ht := by
    obtain ⟨g, s, hs, u, hu, same⟩ := m.exists_eq_range_lift c ht
    have := m.contractible s hs
    rw [same]
    exact (m.isOpenEmbedding_lift c g hs hu).toHomeomorph.symm.contractibleSpace

end Model

end Lueck
