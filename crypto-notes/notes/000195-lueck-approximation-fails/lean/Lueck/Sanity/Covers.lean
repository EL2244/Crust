import Lueck.Topology.FundamentalGroup

/-!
# Tests of the definition of a cover

The number of sheets is the index of the subgroup, and over a finite complex the subgroup determines the cover. So the
limits in Corollary 6.1 depend only on the chains, and not on the covers that are chosen for them.
-/

namespace Lueck.Cover

variable {X : Type} [TopologicalSpace X] {x : X} {N : Subgroup (FundamentalGroup X x)} (E E' : Cover N)

/-- The fundamental group permutes the sheets transitively, with stabilizer `N`. -/
theorem sheets_eq_index : E.sheets = N.index := by
  let _ := E.isCoveringMap.fundamentalGroupMulAction x
  have := E.connected
  have : MulAction.IsPretransitive (FundamentalGroup X x) (E.projection ⁻¹' {x}) := ⟨fun e e' =>
    let γ := PathConnectedSpace.somePath e.1 e'.1
    ⟨.fromPath (.mk ((γ.map E.projection.continuous).cast e.2.symm e'.2.symm)),
      E.isCoveringMap.monodromy_eq_of_map_eq (.mk γ) rfl⟩⟩
  let base : E.projection ⁻¹' {x} := ⟨E.base, E.projection_base⟩
  have stabilizer : N = MulAction.stabilizer _ base :=
    E.range_eq.symm.trans (Subgroup.ext (mem_range_mapOfEq E.isCoveringMap base))
  exact ((congrArg _ stabilizer).trans (MulAction.index_stabilizer_of_transitive _ base)).symm

theorem exists_map [LocallyPathConnectedSpace X] :
    ∃ f : C(E.space, E'.space), f E.base = E'.base ∧ E'.projection ∘ f = E.projection := by
  obtain ⟨Y, _, p, covering, y, rfl, range⟩ := E
  choose chart mem _ using covering.isLocalHomeomorph
  let _ : ChartedSpace X Y := ⟨.univ, chart, mem, fun _ => trivial⟩
  have := ChartedSpace.locallyPathConnectedSpace X Y
  refine (E'.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le E'.projection_base ?_).exists
  rintro _ ⟨γ, rfl⟩
  exact E'.range_eq.ge <|
    range.le ⟨γ, (FundamentalGroup.mapOfEq_apply ..).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)⟩

/-- Two covers that belong to the same subgroup are homeomorphic. -/
theorem nonempty_homeomorph [LocallyPathConnectedSpace X] : Nonempty (E.space ≃ₜ E'.space) := by
  choose f base above using exists_map (N := N)
  have inverse (E E' : Cover N) : f E' E ∘ f E E' = id :=
    have := E.connected
    E.isCoveringMap.eq_of_comp_eq (by fun_prop) continuous_id (by simp [← Function.comp_assoc, above]) E.base
      (by simp [base])
  exact ⟨⟨f E E', f E' E, congrFun (inverse E E'), congrFun (inverse E' E)⟩, map_continuous _, map_continuous _⟩

/-- Over a finite complex, the Betti numbers per sheet depend only on the subgroup. -/
theorem normalizedBetti_eq {m : ℕ} {X : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (finite : X.faces.Finite)
    {x : X.space} {N : Subgroup (FundamentalGroup X.space x)} (E E' : Cover N) (k : Type) [Field k] (i : ℕ) :
    E.normalizedBetti k i = E'.normalizedBetti k i := by
  -- The complex is locally path-connected, being a quotient of the disjoint union of its faces.
  let face (s : X.faces) := convexHull ℝ (s.1 : Set (Fin m → ℝ))
  have := finite.to_subtype
  have compact (s) : CompactSpace (face s) := isCompact_iff_compactSpace.1 (s.1.finite_toSet.isCompact_convexHull ℝ)
  have convex (s) : LocallyPathConnectedSpace (face s) := (convex_convexHull ℝ _).locallyPathConnectedSpace
  let glue (z : Σ s, face s) : X.space := Set.inclusion (X.convexHull_subset_space z.1.2) z.2
  have onto : glue.Surjective := fun y => let ⟨s, hs, mem⟩ := X.mem_space_iff.1 y.2; ⟨⟨⟨s, hs⟩, y, mem⟩, rfl⟩
  have continuous : Continuous glue := continuous_sigma fun s => continuous_inclusion (X.convexHull_subset_space s.2)
  have := (continuous.isClosedMap.isQuotientMap continuous onto).locallyPathConnectedSpace
  obtain ⟨e⟩ := E.nonempty_homeomorph E'
  have same : betti k i E.space = betti k i E'.space :=
    (CategoryTheory.Functor.mapIso _ (TopCat.isoOfHomeo e)).toLinearEquiv.finrank_eq
  rw [normalizedBetti, normalizedBetti, same, sheets_eq_index, sheets_eq_index]

end Lueck.Cover
