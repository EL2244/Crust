import Mathlib
/-!
# Exact functors on derived categories (Fact 3.1 (e))

Mathlib extends an exact functor `F` to the triangulated functor `F.mapDerivedCategory`. This file adds that the
extension commutes with cohomology, and that it respects composition, adjunctions and natural transformations.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits DerivedCategory Functor
open HomologicalComplex (quasiIso single singleMapHomologicalComplex)

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞]
variable (F : 𝒜 ⥤ ℬ) [F.Additive] [F.PreservesHomology] (G : ℬ ⥤ 𝒞) [G.Additive] [G.PreservesHomology]

scoped instance (priority := low) : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
scoped instance (priority := low) : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology

/-- An adjunction extends to complexes. -/
def complexAdjunction {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] [G.Additive] (adjunction : F ⊣ G) :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) where
  unit := NatTrans.mapHomologicalComplex adjunction.unit _
  counit := NatTrans.mapHomologicalComplex adjunction.counit _
  left_triangle_components _ := HomologicalComplex.hom_ext _ _ fun _ => adjunction.left_triangle_components _
  right_triangle_components _ := HomologicalComplex.hom_ext _ _ fun _ => adjunction.right_triangle_components _

variable [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞]

/-- Two functors on a derived category are isomorphic if they are so on complexes. -/
def isoOfComplexes {C : Type*} [Category* C] {Φ Ψ : DerivedCategory 𝒜 ⥤ C} (e : Q ⋙ Φ ≅ Q ⋙ Ψ) : Φ ≅ Ψ :=
  Localization.liftNatIso Q (quasiIso 𝒜 (.up ℤ)) _ _ Φ Ψ e

/-- Hⁱ(F E) = F(Hⁱ E). -/
def homologyMapIso (i : ℤ) : F.mapDerivedCategory ⋙ homologyFunctor ℬ i ≅ homologyFunctor 𝒜 i ⋙ F :=
  isoOfComplexes <| isoWhiskerRight F.mapDerivedCategoryFactors (homologyFunctor ℬ i) ≪≫
    isoWhiskerLeft (F.mapHomologicalComplex _) (homologyFunctorFactors ℬ i) ≪≫
    isoWhiskerLeft (HomologicalComplex.shortComplexFunctor 𝒜 (.up ℤ) i) (ShortComplex.homologyFunctorIso F) ≪≫
    isoWhiskerRight (homologyFunctorFactors 𝒜 i).symm F

/-- The composite of two extensions, on a complex. -/
def compFactors : Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ (F ⋙ G).mapHomologicalComplex _ ⋙ Q :=
  isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
    isoWhiskerLeft (F.mapHomologicalComplex _) G.mapDerivedCategoryFactors

variable {F G}

/-- If `F` followed by `G` is `H`, then the same holds for the extensions. -/
def derivedCompIso {H : 𝒜 ⥤ 𝒞} [H.Additive] [H.PreservesHomology] (e : F ⋙ G ≅ H) :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory :=
  isoOfComplexes <| compFactors F G ≪≫ isoWhiskerRight (NatIso.mapHomologicalComplex e _) Q ≪≫
    H.mapDerivedCategoryFactors.symm

variable {G : ℬ ⥤ 𝒜} [G.Additive] [G.PreservesHomology]

/-- If `G` undoes `F`, then the same holds for the extensions. -/
def derivedCancelIso (e : F ⋙ G ≅ 𝟭 𝒜) : F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ 𝟭 _ :=
  isoOfComplexes <| compFactors F G ≪≫ isoWhiskerRight (NatIso.mapHomologicalComplex e _) Q

scoped instance : CatCommSq (F.mapHomologicalComplex (.up ℤ)) Q Q F.mapDerivedCategory :=
  ⟨F.mapDerivedCategoryFactors.symm⟩

/-- An adjunction between exact functors extends to the derived categories. -/
def derivedAdjunction (adjunction : F ⊣ G) : F.mapDerivedCategory ⊣ G.mapDerivedCategory :=
  (complexAdjunction adjunction).localization Q (quasiIso 𝒜 _) Q (quasiIso ℬ _) _ _

/-- Up to isomorphism, its unit is the old unit, applied to each term of a complex. -/
theorem derivedAdjunction_unit (adjunction : F ⊣ G) (E : DerivedCategory 𝒜) :
    ∃ (X : CochainComplex 𝒜 ℤ) (e₁ : Q.obj X ≅ E) (e₂ : _ ≅ _),
      Q.map ((complexAdjunction adjunction).unit.app X) ≫ e₂.hom =
        e₁.hom ≫ (derivedAdjunction adjunction).unit.app E := by
  refine ⟨_, Q.objObjPreimageIso E,
    (compFactors F G).symm.app _ ≪≫ (F.mapDerivedCategory ⋙ G.mapDerivedCategory).mapIso (Q.objObjPreimageIso E), ?_⟩
  refine (((derivedAdjunction adjunction).unit.naturality _).trans (.trans ?_ (Category.assoc ..))).symm
  exact eq_whisker ((complexAdjunction adjunction).localization_unit_app Q (quasiIso 𝒜 _) Q (quasiIso ℬ _)
    F.mapDerivedCategory G.mapDerivedCategory _) _

/-- The same holds for the counit. -/
theorem derivedAdjunction_counit (adjunction : F ⊣ G) (E : DerivedCategory ℬ) :
    ∃ (X : CochainComplex ℬ ℤ) (e₁ : _ ≅ _) (e₂ : Q.obj X ≅ E), Q.map ((complexAdjunction adjunction).counit.app X) ≫
      e₂.hom = e₁.hom ≫ (derivedAdjunction adjunction).counit.app E := by
  refine ⟨Q.objPreimage E,
    (compFactors G F).symm.app _ ≪≫ (G.mapDerivedCategory ⋙ F.mapDerivedCategory).mapIso (Q.objObjPreimageIso E),
    Q.objObjPreimageIso E, ?_⟩
  have counit : (derivedAdjunction adjunction).counit.app (Q.obj (Q.objPreimage E)) =
      (compFactors G F).hom.app _ ≫ Q.map ((complexAdjunction adjunction).counit.app _) :=
    ((complexAdjunction adjunction).localization_counit_app Q (quasiIso 𝒜 _) Q (quasiIso ℬ _) F.mapDerivedCategory
      G.mapDerivedCategory _).trans (Category.assoc ..).symm
  refine .trans (((compFactors G F).app _).eq_inv_comp.2 ?_) (Category.assoc ..).symm
  exact (((derivedAdjunction adjunction).counit.naturality _).trans ((counit =≫ _).trans (Category.assoc ..))).symm

/-! ## Natural transformations -/

omit [HasDerivedCategory 𝒜] in
/-- Applied to each term of a complex, a natural transformation acts on the cohomology as it does on any object. -/
def homologyArrowIso {G : 𝒜 ⥤ ℬ} [G.Additive] [G.PreservesHomology] (α : F ⟶ G) (X : CochainComplex 𝒜 ℤ) (i : ℤ) :
    Arrow.mk ((homologyFunctor ℬ i).map (Q.map ((NatTrans.mapHomologicalComplex α _).app X))) ≅
      Arrow.mk (α.app (X.homology i)) :=
  Arrow.isoOfNatIso (homologyFunctorFactors ℬ i) (.mk ((NatTrans.mapHomologicalComplex α _).app X)) ≪≫
    Arrow.isoMk' (ShortComplex.homologyMap ((X.sc i).mapNatTrans α)) _ ((X.sc i).mapHomologyIso F)
      ((X.sc i).mapHomologyIso G)
      ((Iso.eq_comp_inv _).1 (((X.sc i).homologyMap_mapNatTrans α).trans (Category.assoc ..).symm)).symm

variable {T : 𝒜 ⥤ 𝒜} [T.Additive] (α : T ⟶ 𝟭 𝒜)

omit [HasDerivedCategory 𝒜] in
theorem mapHomologicalComplex_app_single (M : 𝒜) :
    (NatTrans.mapHomologicalComplex α _).app ((single 𝒜 (.up ℤ) 0).obj M) =
      (singleMapHomologicalComplex T _ 0).hom.app M ≫ (single 𝒜 _ 0).map (α.app M) :=
  HomologicalComplex.to_single_hom_ext (j := 0) (A := M) (show α.app M = 𝟙 _ ≫ 𝟙 _ ≫ α.app M ≫ 𝟙 _ by simp)

/-- A natural transformation to the identity extends to the derived category. -/
def derivedToId [T.PreservesHomology] : T.mapDerivedCategory ⟶ 𝟭 _ :=
  (Localization.fullyFaithfulWhiskeringLeft Q (quasiIso 𝒜 (.up ℤ)) _).preimage
    (T.mapDerivedCategoryFactors.hom ≫ whiskerRight (NatTrans.mapHomologicalComplex α _) Q)

theorem derivedToId_app [T.PreservesHomology] (X : CochainComplex 𝒜 ℤ) : (derivedToId α).app (Q.obj X) =
    T.mapDerivedCategoryFactors.hom.app X ≫ Q.map ((NatTrans.mapHomologicalComplex α _).app X) :=
  congr_app ((Localization.fullyFaithfulWhiskeringLeft Q (quasiIso 𝒜 (.up ℤ)) _).map_preimage
    (X := T.mapDerivedCategory) (Y := 𝟭 _) _) X

/-- If the functor `Φ` inverts `α`, then `Φ` of the cohomology inverts the extension. -/
theorem isIso_derivedToId [T.PreservesHomology] {C : Type*} [Category* C] (Φ : 𝒜 ⥤ C)
    (inverts : ∀ M, IsIso (Φ.map (α.app M))) (i : ℤ) (E : DerivedCategory 𝒜) :
    IsIso ((homologyFunctor 𝒜 i ⋙ Φ).map ((derivedToId α).app E)) := by
  let inverted := (MorphismProperty.isomorphisms C).inverseImage Φ
  have complex (X) : inverted.inverseImage (homologyFunctor 𝒜 i) ((derivedToId α).app (Q.obj X)) := by
    rw [derivedToId_app]
    exact MorphismProperty.RespectsIso.precomp (inverted.inverseImage (homologyFunctor 𝒜 i)) _ _
      ((inverted.arrow_mk_iso_iff (homologyArrowIso α X i)).2 (inverts _))
  exact (NatTrans.isIso_app_iff_of_iso (whiskerRight (derivedToId α) (homologyFunctor 𝒜 i ⋙ Φ))
    (Q.objObjPreimageIso E)).1 (complex _)

end FourierGrowth
