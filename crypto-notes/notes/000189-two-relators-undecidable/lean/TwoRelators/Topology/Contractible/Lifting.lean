import TwoRelators.Topology.Cocycles
import TwoRelators.Topology.Contractible.Simplices

/-!
# A simply connected complex has a trivial edge-path group

A cocycle defines a covering space of the realization. If the realization is simply connected, then the identity lifts to a
section of this covering. Over the open star of a vertex the section stays in one sheet, and the names of these sheets show
that the cocycle is a coboundary.
-/

noncomputable section

namespace TwoRelators.Realization

variable {K : FiniteComplex} {G : Type} [Group G] {c : ℕ → ℕ → G}

/-! ## Open stars -/

/-- The points at which the vertex `v` has positive weight. -/
def openStar (K : FiniteComplex) (v : ℕ) : Set K.realization := Subtype.val ⁻¹' {x | 0 < x v}

theorem exists_mem_openStar (x : K.realization) : ∃ v, x ∈ openStar K v := by
  obtain ⟨s, -, nonneg, -, sum⟩ := mem_realization.1 x.2
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum ▸ one_ne_zero)
  exact ⟨v, (nonneg v).lt_of_ne' hv⟩

/-- An open star is a union of convex sets through its vertex. -/
theorem isPreconnected_openStar (K : FiniteComplex) (v : ℕ) : IsPreconnected (openStar K v) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, openStar, Subtype.image_preimage_coe]
  refine isPreconnected_of_forall (vertex v) fun x ⟨hx, pos⟩ => ?_
  obtain ⟨s, hs, hx⟩ := mem_realization.1 hx
  exact ⟨simplex s ∩ {x | 0 < x v}, Set.inter_subset_inter_left _ (simplex_subset_realization hs),
    ⟨vertex_mem (mem_of_ne_zero hx (ne_of_gt pos)), by simp⟩, ⟨hx, pos⟩,
    ((convex_simplex s).inter (convex_halfSpace_gt (LinearMap.proj v : Point →ₗ[ℝ] ℝ).isLinear 0)).isPreconnected⟩

/-- The open stars of the ends of an edge meet in its midpoint. -/
theorem openStar_inter_nonempty {u v : ℕ} (h : {u, v} ∈ K.faces) : (openStar K u ∩ openStar K v).Nonempty := by
  refine ⟨⟨midpoint ℝ (vertex u) (vertex v), simplex_subset_realization h
    ((convex_simplex _).midpoint_mem (vertex_mem (by simp)) (vertex_mem (by simp)))⟩, ?_⟩
  obtain rfl | ne := eq_or_ne u v
  · simp [openStar]
  · simp [openStar, midpoint_eq_smul_add, ne, ne.symm]

/-- Three vertices whose open stars meet lie in a common face. -/
theorem cocycle_at (hc : K.IsCocycle c) {x : K.realization} {u v w : ℕ} (hu : x ∈ openStar K u) (hv : x ∈ openStar K v)
    (hw : x ∈ openStar K w) : c u v * c v w = c u w :=
  have ⟨_, hs, hx⟩ := mem_realization.1 x.2
  hc u v w <| triangle_mem_faces hs (mem_of_ne_zero hx (ne_of_gt hu)) (mem_of_ne_zero hx (ne_of_gt hv))
    (mem_of_ne_zero hx (ne_of_gt hw))

/-- Near a point, the realization is a union of convex sets through that point. -/
instance : LocallyPathConnectedSpace K.realization := ⟨fun x => Filter.hasBasis_self.2 fun t ht => by
  obtain ⟨U, hU, sub⟩ := (mem_nhds_subtype ..).1 ht
  obtain ⟨V, ⟨hV, convex⟩, VU⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x.1).mem_iff.1 hU
  obtain ⟨s, -, hx⟩ := mem_realization.1 x.2
  let W : Set Point := V ∩ ⋂ v ∈ s.filter (0 < x.1 ·), {y | 0 < y v}
  have near : W ∈ nhds x.1 := Filter.inter_mem hV <| (Filter.biInter_finset_mem _).2 fun v hv =>
    (isOpen_lt continuous_const (continuous_apply v)).mem_nhds (Finset.mem_filter.1 hv).2
  have convexW : Convex ℝ W := convex.inter <| convex_iInter₂ fun v _ =>
    convex_halfSpace_gt (LinearMap.proj v : Point →ₗ[ℝ] ℝ).isLinear 0
  refine ⟨Subtype.val ⁻¹' W, preimage_coe_mem_nhds_subtype.2 (nhdsWithin_le_nhds near), ?_, fun y hy => sub (VU hy.1)⟩
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe]
  refine StarConvex.isPathConnected (fun y ⟨hy, hyW⟩ a b ha hb sum => ?_) ⟨x.2, mem_of_mem_nhds near⟩
  obtain ⟨s', hs', hy⟩ := mem_realization.1 hy
  have inside : x.1 ∈ simplex s' := mem_simplex_of_support hx fun v hv hv' => (hx.1 v).eq_of_not_lt' fun pos =>
    hv' (mem_of_ne_zero hy (Set.mem_iInter₂.1 hyW.2 v (Finset.mem_filter.2 ⟨hv, pos⟩)).ne')
  exact ⟨simplex_subset_realization hs' (convex_simplex s' inside hy ha hb sum),
    convexW (mem_of_mem_nhds near) hyW ha hb sum⟩⟩

/-! ## The covering -/

variable [TopologicalSpace G] [DiscreteTopology G]

/-- Over each open star the sheets are named by the elements of `G`, and the cocycle translates between these names. -/
def covering (hc : K.IsCocycle c) : FiberBundleCore ℕ K.realization G where
  baseSet := openStar K
  isOpen_baseSet v := (isOpen_lt continuous_const (continuous_apply v)).preimage continuous_subtype_val
  indexAt x := (exists_mem_openStar x).choose
  mem_baseSet_at x := (exists_mem_openStar x).choose_spec
  coordChange u v _ g := g * c u v
  coordChange_self v x hv g := by simpa using cocycle_at hc hv hv hv
  continuousOn_coordChange _ _ := by fun_prop
  coordChange_comp u v w x h g := by rw [mul_assoc, cocycle_at hc h.1.1 h.1.2 h.2]

/-- On a simply connected space the identity lifts to the covering. -/
theorem exists_section [SimplyConnectedSpace K.realization] (hc : K.IsCocycle c) :
    ∃ f : C(K.realization, (covering hc).TotalSpace), ∀ x, (f x).proj = x := by
  obtain ⟨x₀⟩ : Nonempty K.realization := inferInstance
  have cov : IsCoveringMap (covering hc).proj := FiberBundle.isCoveringMap
  obtain ⟨f, ⟨-, lifts⟩, -⟩ := cov.existsUnique_continuousMap_lifts (.id _) x₀ ⟨x₀, (1 : G)⟩ rfl
  exact ⟨f, congrFun lifts⟩

/-- A cocycle whose covering has a section is a coboundary. -/
theorem isCoboundary_of_section (hc : K.IsCocycle c) (f : C(K.realization, (covering hc).TotalSpace))
    (hf : ∀ x, (f x).proj = x) : K.IsCoboundary c := by
  let sheet (v : ℕ) (x : K.realization) : G := ((covering hc).localTriv v (f x)).2
  have mem {v x} (h : x ∈ openStar K v) : (f x).proj ∈ openStar K v := by rwa [hf]
  have constant (v : ℕ) : ∃ b ∈ Set.univ, Set.EqOn (sheet v) (fun _ => b) (openStar K v) :=
    (isPreconnected_openStar K v).eqOn_const_of_mapsTo (DiscreteTopology.isDiscrete)
      (((covering hc).localTriv v).continuousOn.comp f.continuous.continuousOn fun _ => mem).snd
      (Set.mapsTo_univ _ _) Set.univ_nonempty
  choose b _ hb using constant
  refine ⟨b, fun u v h => eq_inv_mul_of_mul_eq ?_⟩
  obtain ⟨x, hu, hv⟩ := openStar_inter_nonempty h
  calc b u * c u v = sheet u x * c u v := by rw [hb u hu]
    _ = sheet v x := (covering hc).coordChange_comp _ u v _ ⟨⟨(covering hc).mem_baseSet_at _, mem hu⟩, mem hv⟩ _
    _ = b v := hb v hv

end TwoRelators.Realization
