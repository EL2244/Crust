import FourierGrowth.Modules.Function
/-!
# Projections, and their ranks (Section 5.1)

A projection of degree `d` is a map e : M(-d) → M with e² = t^d e. Its ranks on the fibres of the cohomology define the
function r_e. The projections that we need in Dₙ come from modules: from a matrix of polynomials, and from the
multiplications by `u` and by t - u.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits DerivedCategory GradedModule Module

section
variable {C D : Type*} [Category* C] [Category* D] {T : C ⥤ C} {T' : D ⥤ D} {M : C}

/-- The equation e² = e, in homogeneous form. Here `T` is a twist and `t` is the multiplication by a power of t. -/
def IsProjection (t : T ⟶ 𝟭 C) (e : T.obj M ⟶ M) : Prop := T.map e ≫ e = T.map e ≫ t.app M

/-- A functor that commutes with the twist preserves equations between such products. -/
theorem map_product_eq (F : C ⥤ D) (θ : F ⋙ T' ⟶ T ⋙ F) {e f g : T.obj M ⟶ M} (same : T.map e ≫ f = T.map e ≫ g) :
    T'.map (θ.app M ≫ F.map e) ≫ θ.app M ≫ F.map f = T'.map (θ.app M ≫ F.map e) ≫ θ.app M ≫ F.map g := by
  have natural : T'.map (F.map e) ≫ θ.app M = θ.app _ ≫ F.map (T.map e) := θ.naturality e
  simp only [T'.map_comp, Category.assoc, reassoc_of% natural, ← F.map_comp, same]

theorem IsProjection.map {t : T ⟶ 𝟭 C} {t' : T' ⟶ 𝟭 D} {e : T.obj M ⟶ M} (projection : IsProjection t e) (F : C ⥤ D)
    (θ : F ⋙ T' ⟶ T ⋙ F) (same : t'.app (F.obj M) = θ.app M ≫ F.map (t.app M)) :
    IsProjection t' (M := F.obj M) (θ.app M ≫ F.map e) :=
  (map_product_eq F θ projection).trans (whisker_eq _ same.symm)

end

variable {K : Type} [Field K] {n : ℕ} {d : ℤ}

-- The construction of the fibres plays no part here.
seal fibre

/-- Isomorphic maps have the same rank. -/
theorem rank_map_congr {C : Type*} [Category* C] (Φ : C ⥤ ModuleCat.{0} K) {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : Arrow.mk f ≅ Arrow.mk g) : rank (Φ.map f) = rank (Φ.map g) := by
  obtain ⟨left, right, square⟩ : ∃ (left : A ≅ A') (right : B ≅ B'), left.hom ≫ g = f ≫ right.hom :=
    ⟨Arrow.leftFunc.mapIso e, Arrow.rightFunc.mapIso e, Arrow.w e.hom⟩
  rw [← rank_comp_mono _ (Φ.map right.hom), ← Φ.map_comp, ← square, Φ.map_comp, rank_epi_comp]

/-- The function r_e of a morphism. -/
def rankFunction {A B : DerivedCategory (GradedModule K n)} (e : A ⟶ B) (x : Fin n → Bool) : ℝ :=
  alternating fun i => rank ((fibre x).map ((homologyFunctor _ i).map e))

theorem rankFunction_iso_comp {A A' B : DerivedCategory (GradedModule K n)} (iso : A' ≅ A) (e : A ⟶ B) (x) :
    rankFunction (iso.hom ≫ e) x = rankFunction e x := by
  simp only [rankFunction, CategoryTheory.Functor.map_comp, rank_epi_comp]

theorem rankFunction_single {A B : GradedModule K n} (e : A ⟶ B) (x) :
    rankFunction ((singleFunctor _ 0).map e) x = rank ((fibre x).map e) := by
  rw [rankFunction, alternating_single, Int.cast_natCast, Nat.cast_inj]
  · exact rank_map_congr (fibre x) (Arrow.isoOfNatIso (singleFunctorCompHomologyFunctorIso _ 0) (.mk e))
  · exact fun i ne => rank_of_isZero _ ((fibre x).map_isZero (𝒟.isZero_homology_single B ne))

theorem rankFunction_natTrans {m : ℕ} {F G : GradedModule K m ⥤ GradedModule K n} [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] (α : F ⟶ G) (X : CochainComplex (GradedModule K m) ℤ) (x) :
    rankFunction (Q.map ((NatTrans.mapHomologicalComplex α _).app X)) x =
      alternating fun i => rank ((fibre x).map (α.app (X.homology i))) :=
  congrArg (fun a => (alternating a : ℝ)) (funext fun i => rank_map_congr (fibre x) (homologyArrowIso α X i))

namespace 𝒟

/-! ## Multiplication by t does not change the fibres -/

/-- Multiplication by t^d. -/
def timesT (nonneg : 0 ≤ d) : (twist (-d) : 𝒟 K n ⥤ _) ⟶ 𝟭 _ where
  app E := ObjectProperty.homMk ((derivedToId (GradedModule.timesT K n d nonneg)).app E.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((derivedToId (GradedModule.timesT K n d nonneg)).naturality f.hom)

theorem isIso_timesT (nonneg : 0 ≤ d) (i x) (E : 𝒟 K n) :
    IsIso ((ObjectProperty.ι _ ⋙ homologyFunctor _ i ⋙ fibre x).map ((timesT nonneg).app E)) :=
  isIso_derivedToId (GradedModule.timesT K n d nonneg) (fibre x) (isIso_fibre_timesT · nonneg) i E.obj

end 𝒟

theorem r_twist (nonneg : 0 ≤ d) (E : 𝒟 K n) : r ((𝒟.twist (-d)).obj E) = r E := funext fun x => by
  rw [r, r, euler_lift, euler_def, euler_def, Int.cast_inj]
  exact congrArg alternating <| funext fun i =>
    (asIso ((fibre x).map ((timesT K n d nonneg).app (E.H i)))).toLinearEquiv.finrank_eq

/-- If J → M → J is the identity up to degrees, then on every fibre `p` is surjective and `j` is injective. -/
theorem rank_of_retract {C : Type*} [Category* C] {T : C ⥤ C} {t : T ⟶ 𝟭 C} {M J : C} {p : T.obj M ⟶ J} {j : J ⟶ M}
    (retract : T.map j ≫ p = t.app J) (Φ : C ⥤ ModuleCat.{0} K) (inverts : ∀ E, IsIso (Φ.map (t.app E))) :
    rank (Φ.map (p ≫ j)) = finrank K (Φ.obj J) := by
  have round : Φ.map (T.map j) ≫ Φ.map p = Φ.map (t.app J) := by rw [← Φ.map_comp, retract]
  have natural : Φ.map j = inv (Φ.map (t.app J)) ≫ Φ.map (T.map j) ≫ Φ.map (t.app M) := by
    rw [IsIso.eq_inv_comp, ← Φ.map_comp, ← Φ.map_comp]
    exact Φ.congr_map (t.naturality j).symm
  have := epi_of_epi_fac round
  have := mono_of_mono_fac round
  have : Mono (Φ.map j) := by rw [natural]; infer_instance
  rw [Φ.map_comp, rank_epi_comp, rank_of_mono]

/-- So `J` then represents the rank of M → J → M. -/
theorem r_of_retract {nonneg : 0 ≤ d} {M J : 𝒟 K n} {p : (𝒟.twist (-d)).obj M ⟶ J} {j : J ⟶ M}
    (retract : (𝒟.twist (-d)).map j ≫ p = (𝒟.timesT nonneg).app J) : r J = rankFunction (p ≫ j).hom := by
  funext x
  rw [r, euler_def, rankFunction, Int.cast_inj]
  exact congrArg alternating <| funext fun i =>
    (rank_of_retract retract (ObjectProperty.ι _ ⋙ homologyFunctor _ i ⋙ fibre x) (𝒟.isIso_timesT nonneg i x)).symm

/-! ## The projections that we use -/

/-- A projection on a module is one on the object of Dₙ, with the same ranks. -/
theorem exists_projection_of_module {M : GradedModule K n} (finite : M.IsFinite) (nonneg : 0 ≤ d)
    {e : (twistFunctor K n (-d)).obj M ⟶ M} (projection : IsProjection (timesT K n d nonneg) e) :
    ∃ e' : (𝒟.twist (-d)).obj (𝒟.of finite) ⟶ 𝒟.of finite, IsProjection (𝒟.timesT nonneg) e' ∧
      ∀ x, rankFunction e'.hom x = rank ((fibre x).map e) := by
  let T := twistFunctor K n (-d)
  let θ := HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0
  let single := HomologicalComplex.single (GradedModule K n) (.up ℤ) 0
  have complex := projection.map (t' := NatTrans.mapHomologicalComplex (timesT K n d nonneg) (.up ℤ)) single θ.hom
    (mapHomologicalComplex_app_single _ M)
  have derived := complex.map Q T.mapDerivedCategoryFactors.hom (derivedToId_app (timesT K n d nonneg) _)
  refine ⟨ObjectProperty.homMk
    (T.mapDerivedCategoryFactors.hom.app (single.obj M) ≫ Q.map (θ.hom.app M ≫ single.map e)),
    ObjectProperty.hom_ext _ derived, fun x => ?_⟩
  refine (rankFunction_iso_comp (T.mapDerivedCategoryFactors.app _) _ x).trans <|
    (congrArg (rankFunction · x) (Q.map_comp _ _)).trans <|
    (rankFunction_iso_comp (Q.mapIso (θ.app M)) ((singleFunctor _ 0).map e) x).trans (rankFunction_single e x)

theorem rankFunction_half {E : 𝒟 K (n + 1)} {X} (iso : Q.obj X ≅ E.obj) (b y) :
    rankFunction (Q.map ((NatTrans.mapHomologicalComplex (half K n b) _).app X)) y = r E (Fin.cons b y) := by
  have same (i) : X.homology i ≅ E.H i := ((homologyFunctorFactors _ i).app X).symm ≪≫ (homologyFunctor _ i).mapIso iso
  simp only [rankFunction_natTrans, r, euler_def, rank, finrank_range_half,
    fun i => ((fibre (Fin.cons b y)).mapIso (same i)).toLinearEquiv.finrank_eq]

/-- Multiplication by t - u and by `u` gives two projections on Res E. Their product is zero, and their ranks are the
two halves of r_E. -/
theorem exists_half_projections (E : 𝒟 K (n + 1)) :
    ∃ (M : 𝒟 K n) (_ : 𝒟.Res.obj E ≅ M) (e : Bool → ((𝒟.twist (-1)).obj M ⟶ M)),
      (∀ b, IsProjection (𝒟.timesT zero_le_one) (e b)) ∧ (𝒟.twist (-1)).map (e true) ≫ e false = 0 ∧
      ∀ b y, rankFunction (e b).hom y = r E (Fin.cons b y) := by
  obtain ⟨X, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage Q E.obj
  let θ := (twistFunctor K n (-1)).mapDerivedCategoryFactors
  let A := ((resFunctor K n).mapHomologicalComplex _).obj X
  let e (b) : ((twistFunctor K n (-1)).mapHomologicalComplex _).obj A ⟶ A :=
    (NatTrans.mapHomologicalComplex (half K n b) _).app X
  have same : (𝒟.Res.obj E).obj ≅ Q.obj A :=
    (resFunctor K n).mapDerivedCategory.mapIso iso.symm ≪≫ (resFunctor K n).mapDerivedCategoryFactors.app X
  refine ⟨⟨_, ObjectProperty.prop_of_iso _ same (𝒟.Res.obj E).property⟩, ObjectProperty.isoMk _ same,
    fun b => ObjectProperty.homMk (θ.hom.app A ≫ Q.map (e b)), fun b => ?_, ?_, fun b y => ?_⟩
  · have complex : IsProjection (NatTrans.mapHomologicalComplex (timesT K n 1 zero_le_one) (.up ℤ)) (e b) :=
      HomologicalComplex.hom_ext _ _ fun i => half_idempotent (X.X i) b
    exact ObjectProperty.hom_ext _ (complex.map Q θ.hom (derivedToId_app (timesT K n 1 zero_le_one) A))
  · have zero := map_product_eq Q θ.hom (e := e true) (f := e false) (g := 0) <|
      (HomologicalComplex.hom_ext _ 0 fun i => half_comp_half (X.X i)).trans comp_zero.symm
    rw [Q.map_zero, comp_zero, comp_zero] at zero
    exact ObjectProperty.hom_ext _ zero
  · exact (rankFunction_iso_comp (θ.app A) (Q.map (e b)) y).trans (rankFunction_half iso b y)

end FourierGrowth
