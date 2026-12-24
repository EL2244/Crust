import RelationGap.Theorems

/-!
# A comparison with Mathlib's group cohomology

If the universal cover has no homology in positive degrees, its singular chains are a free resolution of ℤ over the group
ring. So the cohomology with local coefficients of `Definitions/Topology.lean` must agree with the cohomology of the group,
which Mathlib defines.
-/

noncomputable section

open CategoryTheory
open Finsupp (single)

namespace RelationGap

namespace UniversalCover

variable {X : Type} [TopologicalSpace X] (U : UniversalCover X)

/-- The n-chains of the cover, as a representation of the deck group. -/
abbrev chainRep (n : ℕ) : Rep ℤ U.deck := .of (X := Chain U n)
  { toFun g := Chain.map (U.deckMap g)
    map_one' := LinearMap.ext Chain.map_id
    map_mul' g h := LinearMap.ext fun z => (Chain.map_map (U.deckMap g) (U.deckMap h) z).symm }

attribute [local instance high] Rep.hV2 in
/-- The deck group permutes the simplices freely, so a map may be chosen freely on one simplex in each orbit. -/
instance (n : ℕ) : Projective (U.chainRep n) where
  factors {E Y} f e _ := by
    let _ : MulAction U.deck C(Δ n, U) := { smul g := (U.deckMap g).comp, one_smul _ := rfl, mul_smul _ _ _ := rfl }
    let rep (σ : C(Δ n, U)) : C(Δ n, U) := (Quotient.mk (MulAction.orbitRel U.deck _) σ).out
    have hrep (g) (σ) : rep ((U.deckMap g).comp σ) = rep σ :=
      congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel U.deck _) (MulAction.mem_orbit σ g))
    choose γ hγ using fun σ => show ∃ g, (U.deckMap g).comp (rep σ) = σ from
      Quotient.exact (s := MulAction.orbitRel U.deck _) (Quotient.out_eq ⟦σ⟧).symm
    choose y hy using fun σ => (Rep.epi_iff_surjective e).1 ‹_› (f.hom (single σ 1))
    let D : Chain U n →ₗ[ℤ] E := Finsupp.linearCombination ℤ fun σ => E.ρ (γ σ) (y (rep σ))
    refine ⟨Rep.ofHom ⟨D, fun g => Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_⟩,
      Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_))⟩
    · have : γ ((U.deckMap g).comp σ) = g * γ σ := by
        have e := (hγ ((U.deckMap g).comp σ)).trans (congrArg _ (hγ σ).symm)
        rw [hrep] at e
        exact U.deck_free (DFunLike.congr_fun e (vertex 0))
      simp [D, hrep, this]
    · have := Rep.hom_comm_apply f (γ σ) (single (rep σ) 1)
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Chain.map_single, hγ] at this
      refine (congrArg e.hom ((Finsupp.linearCombination_single ..).trans (E.hV2.one_smul _))).trans ?_
      exact (Rep.hom_comm_apply e _ _).trans ((congrArg _ (hy _)).trans this.symm)

/-- The singular chain complex of the cover, as a complex of representations. -/
def chainComplex : ChainComplex (Rep ℤ U.deck) ℕ :=
  .of U.chainRep (fun _ => Rep.ofHom ⟨boundary, fun g => LinearMap.ext (boundary_map (U.deckMap g))⟩)
    fun _ => Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext boundary_boundary))

theorem chainComplex_d (n : ℕ) (z : Chain U (n + 1)) : (U.chainComplex.d (n + 1) n).hom z = boundary z := by
  simp only [chainComplex, ChainComplex.of_d]
  rfl

/-- The augmentation, as a map to ℤ in degree zero. -/
def toPoint : U.chainComplex ⟶ (ChainComplex.single₀ _).obj (Rep.trivial ℤ U.deck ℤ) :=
  (U.chainComplex.toSingle₀Equiv _).symm
    ⟨Rep.ofHom ⟨augmentation, fun g => Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp)⟩,
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z =>
        (congrArg augmentation (U.chainComplex_d 0 z)).trans (augmentation_boundary z)))⟩

theorem toPoint_zero (z : Chain U 0) : (U.toPoint.f 0).hom z = augmentation z := by
  rw [show U.toPoint.f 0 = _ from ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _]
  rfl

attribute [local instance high] Rep.hV2 in
private theorem exact_of {G : Type} [Group G] (S : ShortComplex (Rep.{0} ℤ G))
    (h : ∀ x, S.g.hom x = 0 → ∃ y, S.f.hom y = x) : S.Exact :=
  (S.exact_map_iff_of_faithful (forget₂ (Rep ℤ G) (ModuleCat ℤ))).1 ((ShortComplex.moduleCat_exact_iff _).2 h)

/-- If the cover is acyclic, this complex is a resolution of ℤ. -/
def resolution (acyclic : ∀ i > 0, Subsingleton (Homology U i)) : ProjectiveResolution (Rep.trivial ℤ U.deck ℤ) where
  complex := U.chainComplex
  projective n := inferInstanceAs (Projective (U.chainRep n))
  π := U.toPoint
  quasiIso := ⟨fun
    | 0 => by
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      have u : U := Classical.arbitrary U
      refine ⟨exact_of _ fun (z : Chain U 0) hz => ?_, (Rep.epi_iff_surjective _).2 fun k : ℤ =>
        ⟨single (.const _ u) k, (U.toPoint_zero _).trans (augmentation_single _ k)⟩⟩
      -- Join every point to u.
      let D : Chain U 0 →ₗ[ℤ] Chain U 1 := Finsupp.linearCombination ℤ fun σ =>
        single (PathConnectedSpace.somePath u (σ (vertex 0))).toEdge 1
      have := apply_eq_of_single (boundary ∘ₗ D) (.id - augmentation.smulRight (single (.const _ u) 1)) z fun σ => by
        rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Path.toEdge, boundary_edge,
          eq_const_of_degree_zero σ]
        simp
      have zero : augmentation z = 0 := (U.toPoint_zero z).symm.trans hz
      exact ⟨D z, (U.chainComplex_d 0 _).trans (this.trans (by simp [zero]))⟩
    | n + 1 => by
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
      refine exact_of _ fun z hz => ?_
      obtain ⟨y, hy⟩ := relBoundaries_univ_empty.le <| subsingleton_homology_iff.1 (acyclic _ n.succ_pos)
        (relCycles_univ_empty.ge (show z ∈ cycles U (n + 1) from (U.chainComplex_d n z).symm.trans hz))
      exact ⟨y, (U.chainComplex_d _ y).trans hy⟩⟩

end UniversalCover

/-- If the universal cover is acyclic, H³ with local coefficients vanishes just when Mathlib's H³ of the group does. -/
theorem h3Vanishes_iff_groupCohomology {X : Type} [TopologicalSpace X] (U : UniversalCover X)
    (acyclic : ∀ i > 0, Subsingleton (Homology U i)) (M : Type) [AddCommGroup M] [DistribMulAction U.deck M] :
    U.H3Vanishes M ↔ Subsingleton (groupCohomology (Rep.ofDistribMulAction ℤ U.deck M) 3) := by
  rw [(groupCohomologyIso _ 3 (U.resolution acyclic)).toLinearEquiv.toEquiv.subsingleton_congr,
    ← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 2 3 4 (by simp) (by simp), ShortComplex.moduleCat_exact_iff, U.h3Vanishes_iff]
  -- A cochain is a map of representations.
  let hom {n} (φ : Chain U n →ₗ[ℤ] M) (h : φ ∈ U.localCochains M n) : U.chainRep n ⟶ .ofDistribMulAction ℤ U.deck M :=
    Rep.ofHom ⟨φ, fun g => LinearMap.ext (h g)⟩
  have d (n) (φ : U.chainRep n ⟶ .ofDistribMulAction ℤ U.deck M) (z) :
      (U.chainComplex.d (n + 1) n ≫ φ).hom z = φ.hom (boundary z) := congrArg φ.hom (U.chainComplex_d n z)
  refine ⟨fun h (φ : U.chainRep 3 ⟶ _) hφ => ?_, fun h φ hφ cocycle => ?_⟩
  · obtain ⟨ψ, hψ, e⟩ := h φ.hom.toLinearMap (Rep.hom_comm_apply φ) fun z => (d 3 φ z).symm.trans (congrArg (·.hom z) hφ)
    exact ⟨hom ψ hψ, Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z => (d 2 _ z).trans (e z).symm))⟩
  · obtain ⟨ψ : U.chainRep 2 ⟶ _, e⟩ := h (hom φ hφ)
      (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z => (d 3 _ z).trans (cocycle z))))
    exact ⟨ψ.hom.toLinearMap, Rep.hom_comm_apply ψ, fun z => (congrArg (·.hom z) e).symm.trans (d 2 ψ z)⟩

/-- The wedge of two circles meets the hypothesis, with a group that is not abelian. -/
theorem exists_acyclic_cover : ∃ (X : CWSpace) (U : UniversalCover X), Nonempty (U.deck ≃* FreeGroup Bool) ∧
    ∀ i > 0, Subsingleton (Homology U i) := by
  obtain ⟨K⟩ := nonempty_presentationComplex (Empty.elim : Empty → FreeGroup Bool)
  have group := K.spells.hasFundamentalGroup K.dimLE
  have := group.1
  obtain ⟨U⟩ := K.dimLE.nonempty_universalCover
  refine ⟨K.K, U, ?_, fun i hi => ?_⟩
  · obtain ⟨-, x, ⟨e⟩⟩ := group
    obtain ⟨-, y, ⟨e'⟩⟩ := U.hasFundamentalGroup_deck
    exact ⟨((e'.symm.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x)).trans e).trans <|
      (QuotientGroup.quotientMulEquivOfEq (by simp)).trans QuotientGroup.quotientBot⟩
  obtain rfl | hi := (Nat.succ_le_of_lt hi).eq_or_lt
  · have u : U := Classical.arbitrary U
    obtain ⟨e⟩ := HasFundamentalGroup.homology_one (X := U) ⟨inferInstance, u, ⟨.refl _⟩⟩
    have : Subsingleton (FundamentalGroup U u) := inferInstanceAs (Subsingleton (Path.Homotopic.Quotient u u))
    have : Subsingleton (Additive (Abelianization (FundamentalGroup U u))) := QuotientGroup.mk_surjective.subsingleton
    exact e.injective.subsingleton
  · have graph : K.K.DimLE 1 := fun m hm => by
      obtain rfl | hm := (Nat.succ_le_of_lt hm).eq_or_lt
      exacts [K.spells.twoCell.symm.isEmpty, K.dimLE m hm]
    have := homologyVanishes_of_attachments (B := fun n => U.proj ⁻¹' K.K.below n) (by simp)
      (fun n => (K.K.attachment n).preimage U.isCoveringMap) hi
    rw [graph.below_eq_univ] at this
    exact subsingleton_homology_iff.2 this

end RelationGap
