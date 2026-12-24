import FourierGrowth.Modules.Functors
import FourierGrowth.Triangulated.ExactFunctors
import FourierGrowth.Triangulated.Triangles
/-!
# The categories Dₙ (Section 4.1)

Dₙ consists of those objects of the derived category of graded Aₙ-modules whose cohomology is bounded and finitely
generated. It is a triangulated category, and inherits the standard t-structure and the four exact functors.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits DerivedCategory GradedModule Pretriangulated

variable (K : Type) [Field K] (n : ℕ)

/-- The cohomology is bounded and finitely generated. -/
def hasFiniteCohomology : ObjectProperty (DerivedCategory (GradedModule K n)) :=
  fun E => TStructure.t.bounded E ∧ ∀ i, IsFinite ((homologyFunctor _ i).obj E)

instance : (hasFiniteCohomology K n).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨TStructure.t.bounded.prop_of_iso e h.1, fun i => (h.2 i).of_iso (Functor.mapIso _ e)⟩

open ZeroObject HomologySequence in
instance : (hasFiniteCohomology K n).IsTriangulated where
  exists_zero :=
    ⟨0, isZero_zero _, ObjectProperty.prop_zero _, fun _ => .of_isZero (Functor.map_isZero _ (isZero_zero _))⟩
  isStableUnderShiftBy a := ⟨fun E h => ⟨TStructure.t.bounded.le_shift a E h.1, fun i =>
    (h.2 (a + i)).of_iso (((homologyFunctor _ 0).shiftIso a i _ rfl).app E).symm⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    ⟨TStructure.t.bounded.ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1, fun i =>
      .of_exact (exact₁ T hT (i - 1) i) (exact₂ T hT i) (exact₃ T hT i (i + 1)) (h₃.2 _) (h₁.2 _) (h₃.2 _) (h₁.2 _)⟩

/-- The truncations of an object have part of its cohomology. -/
instance : (hasFiniteCohomology K n).HasInducedTStructure TStructure.t where
  exists_triangle_zero_one E hE := by
    obtain ⟨X, Y, hX, hY, f, g, h, hT, bounded, -⟩ :=
      ObjectProperty.HasInducedTStructure.exists_triangle_zero_one (t := TStructure.t) E hE.1
    rw [ObjectProperty.isoClosure_eq_self] at bounded
    have finite : hasFiniteCohomology K n X := by
      refine ⟨bounded, fun i => ?_⟩
      obtain pos | nonpos := lt_or_ge 0 i
      · exact .of_isZero (isZero_of_isLE X 0 i pos)
      have : Mono ((homologyFunctor _ i).map f) := (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i).2
        ((isZero_of_isGE Y 1 (i - 1) (by omega)).eq_of_src ..)
      have : Epi ((homologyFunctor _ i).map f) := (HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2
        ((isZero_of_isGE Y 1 i (by omega)).eq_of_tgt ..)
      have := isIso_of_mono_of_epi ((homologyFunctor _ i).map f)
      exact (hE.2 i).of_iso (asIso ((homologyFunctor _ i).map f)).symm
    exact ⟨X, Y, hX, hY, f, g, h, hT, ObjectProperty.le_isoClosure _ _ finite,
      ObjectProperty.ext_of_isTriangulatedClosed₃' _ _ hT finite hE⟩

/-- The category Dₙ. -/
abbrev 𝒟 := (hasFiniteCohomology K n).FullSubcategory

namespace 𝒟
variable {K n} {m : ℕ}

/-- The cohomology Hⁱ(E). -/
abbrev H (E : 𝒟 K n) (i : ℤ) : GradedModule K n := (homologyFunctor _ i).obj E.obj

theorem isFinite_H (E : 𝒟 K n) (i : ℤ) : (E.H i).IsFinite := E.property.2 i

theorem finite_support (E : 𝒟 K n) : {i | ¬ IsZero (E.H i)}.Finite := by
  obtain ⟨⟨a, _⟩, b, _⟩ := E.property.1
  exact (Set.finite_Icc a b).subset fun i h =>
    ⟨not_lt.1 fun lt => h (isZero_of_isGE _ a i lt), not_lt.1 fun lt => h (isZero_of_isLE _ b i lt)⟩

/-- The standard t-structure. -/
abbrev standard : Triangulated.TStructure (𝒟 K n) := (hasFiniteCohomology K n).tStructure TStructure.t

theorem isZero_homology_single (M : GradedModule K n) {i : ℤ} (ne : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj ((singleFunctor _ 0).obj M)) :=
  ne.lt_or_gt.elim (isZero_of_isGE _ 0 i ·) (isZero_of_isLE _ 0 i ·)

/-- A finitely generated module, as a complex with one term. -/
abbrev of {M : GradedModule K n} (finite : M.IsFinite) : 𝒟 K n where
  obj := (singleFunctor _ 0).obj M
  property := ⟨⟨⟨0, inferInstance⟩, 0, inferInstance⟩, fun i => by
    obtain rfl | ne := eq_or_ne i 0
    · exact finite.of_iso ((singleFunctorCompHomologyFunctorIso _ 0).app M).symm
    · exact .of_isZero (isZero_homology_single M ne)⟩

def ofIso {A B : GradedModule K n} (hA : A.IsFinite) (hB : B.IsFinite) (e : A ≅ B) : of hA ≅ of hB :=
  ObjectProperty.isoMk _ ((singleFunctor _ 0).mapIso e)

theorem isZero_of {M : GradedModule K n} (finite : M.IsFinite) (zero : IsZero M) : IsZero (of finite) :=
  .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ ((singleFunctor _ 0).map_isZero zero)

/-- A short exact sequence is a triangle. -/
theorem isExtension_of {S : ShortComplex (GradedModule K n)} (exact : S.ShortExact) (h₁ : IsFinite S.X₁)
    (h₂ : IsFinite S.X₂) (h₃ : IsFinite S.X₃) : IsExtension (of h₁) (of h₂) (of h₃) :=
  .of_map (ObjectProperty.ι _) (.of_distinguished exact.singleTriangle_distinguished)

/-! ## Exact functors -/

/-- The functor preserves finite generation. -/
class PreservesFinite (F : GradedModule K n ⥤ GradedModule K m) : Prop where
  finite (F) {M} : IsFinite M → IsFinite (F.obj M)

instance (d : ℤ) : PreservesFinite (twistFunctor K n d) := ⟨(·.twist d)⟩
instance : PreservesFinite (resFunctor K n) := ⟨.res⟩
instance : PreservesFinite (indFunctor K n) := ⟨.ind⟩
instance : PreservesFinite (negateFunctor K n) := ⟨.negate⟩

section
open PreservesFinite
variable (F : GradedModule K n ⥤ GradedModule K m) [F.Additive] [F.PreservesHomology] [PreservesFinite F]

/-- An exact functor that preserves finite generation acts on the categories Dₙ. -/
def lift : 𝒟 K n ⥤ 𝒟 K m :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F.mapDerivedCategory) fun E => by
    obtain ⟨⟨a, _⟩, b, _⟩ := E.property.1
    have zero {i} (h : IsZero (H E i)) := (F.map_isZero h).of_iso ((homologyMapIso F i).app E.obj)
    exact ⟨⟨⟨a, (isGE_iff _ _).2 fun i lt => zero (isZero_of_isGE _ a i lt)⟩,
      b, (isLE_iff _ _).2 fun i lt => zero (isZero_of_isLE _ b i lt)⟩,
      fun i => (finite F (isFinite_H E i)).of_iso ((homologyMapIso F i).app E.obj).symm⟩

instance : (lift F).CommShift ℤ := by unfold lift; infer_instance

instance : (lift F).IsTriangulated := ObjectProperty.isTriangulated_lift ..

def homologyLift (E : 𝒟 K n) (i : ℤ) : H ((lift F).obj E) i ≅ F.obj (E.H i) := (homologyMapIso F i).app E.obj

def liftOf {M : GradedModule K n} (hM : M.IsFinite) : (lift F).obj (of hM) ≅ of (finite F hM) :=
  ObjectProperty.isoMk _ ((F.mapDerivedCategorySingleFunctor 0).app M)

theorem isLE_iff {E : 𝒟 K n} {ν : ℤ} : standard.IsLE E ν ↔ ∀ i, ν < i → IsZero (E.H i) :=
  (ObjectProperty.tStructure_isLE_iff ..).trans (DerivedCategory.isLE_iff ..)

theorem isGE_iff {E : 𝒟 K n} {ν : ℤ} : standard.IsGE E ν ↔ ∀ i < ν, IsZero (E.H i) :=
  (ObjectProperty.tStructure_isGE_iff ..).trans (DerivedCategory.isGE_iff ..)

/-- An equivalence stays an equivalence. -/
theorem isEquivalence_lift (G : GradedModule K m ⥤ GradedModule K n) [G.Additive] [G.PreservesHomology]
    [PreservesFinite G] (e : F ⋙ G ≅ 𝟭 _) (e' : G ⋙ F ≅ 𝟭 _) : (lift F).IsEquivalence :=
  .mk' (lift G)
    (Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
      (Functor.isoWhiskerLeft (hasFiniteCohomology K n).ι (derivedCancelIso e).symm))
    (Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
      (Functor.isoWhiskerLeft (hasFiniteCohomology K m).ι (derivedCancelIso e')))

end

/-- The twist E(d). -/
abbrev twist (d : ℤ) : 𝒟 K n ⥤ 𝒟 K n := lift (twistFunctor K n d)

/-- Forget the first variable. -/
abbrev Res : 𝒟 K (n + 1) ⥤ 𝒟 K n := lift (resFunctor K n)

/-- Add a free variable. -/
abbrev Ind : 𝒟 K n ⥤ 𝒟 K (n + 1) := lift (indFunctor K n)

/-- Negate the first variable. -/
abbrev negate : 𝒟 K (n + 1) ⥤ 𝒟 K (n + 1) := lift (negateFunctor K n)

instance (d : ℤ) : (twist d : 𝒟 K n ⥤ _).IsEquivalence :=
  isEquivalence_lift _ (twistFunctor K n (-d)) (twistCancel K n (add_neg_cancel d)) (twistCancel K n (neg_add_cancel d))

instance : (negate : 𝒟 K (n + 1) ⥤ _).IsEquivalence :=
  isEquivalence_lift _ (negateFunctor K n) (negateCancel K n) (negateCancel K n)

end 𝒟
end FourierGrowth
