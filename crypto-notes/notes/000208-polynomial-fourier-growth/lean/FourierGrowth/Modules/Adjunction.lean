import FourierGrowth.Modules.Charge
/-!
# Adding a variable is left adjoint to forgetting it (Lemma 4.2)

The unit and the counit belong to short exact sequences of modules. These are natural, so they give short exact
sequences of complexes, and hence triangles.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits DerivedCategory GradedModule

namespace GradedModule
variable (K : Type) [Field K] (n : ℕ)

variable {K n} in
/-- Multiplication by `u`, into degree `j`. -/
abbrev timesU (M : GradedModule K (n + 1)) (j : ℤ) := M.act (Fin.cons true ⊥) (j + -1) j

/-- **Lemma 4.2 (b).** The unit is a ↦ a + u·0, and the counit evaluates a + ub. -/
def adjunction : indFunctor K n ⊣ resFunctor K n where
  unit.app X := homMk (A := X) (B := (ind X).res) (fun _ => .inl K _ _) (by simp)
  unit.naturality _ _ f := hom_ext fun _ _ => Prod.ext rfl (map_zero (f.app _).hom).symm
  counit.app M := homMk (A := (res M).ind) (B := M) (fun j => LinearMap.coprod .id (timesU M j))
    (by simp [Fin.forall_fin_succ_pi])
  counit.naturality A B f := hom_ext fun j (v : A.obj ⟨j⟩ × A.obj ⟨j + -1⟩) =>
    show f.app _ v.1 + timesU B j (f.app _ v.2) = f.app _ (v.1 + timesU A j v.2) by simp
  left_triangle_components X := hom_ext fun j (v : X.obj ⟨j⟩ × X.obj ⟨j + -1⟩) =>
    show (v.1, 0) + (ind X).timesU j (v.2, 0) = v by simp
  right_triangle_components M := hom_ext fun j (v : M.obj ⟨j⟩) => show v + timesU M j 0 = v by simp

/-- The coefficient of `u`, which is the cokernel of the unit. -/
def coefficient : indFunctor K n ⋙ resFunctor K n ⟶ twistFunctor K n (-1) where
  app X := homMk (A := (ind X).res) (B := twist (-1) X) (fun _ => .snd K _ _) (by simp)
  naturality _ _ _ := rfl

/-- The kernel of the counit, v ↦ u ⊗ v - 1 ⊗ uv. -/
def relation : negateFunctor K n ⋙ twistFunctor K (n + 1) (-1) ⟶ resFunctor K n ⋙ indFunctor K n where
  app M := homMk (A := (negate M).twist (-1)) (B := (res M).ind) (fun j => LinearMap.prod (-timesU M j) .id)
    (by simp [Fin.forall_fin_succ_pi, neg_add_eq_sub])
  naturality A B f := hom_ext fun j (v : A.obj ⟨j + -1⟩) =>
    Prod.ext (show -timesU B j (f.app _ v) = f.app _ (-timesU A j v) by simp) rfl

variable {K n}

/-- **Lemma 4.2 (a)** for modules: 0 → X → Res Ind X → X(-1) → 0. -/
theorem shortExact_unit (X : GradedModule K n) :
    (ShortComplex.mk ((adjunction K n).unit.app X) ((coefficient K n).app X) rfl).ShortExact :=
  shortExact _ (fun _ _ _ h => congrArg Prod.fst h) (fun j => .inl_snd (R := K) (M := X.obj ⟨j⟩) (N := X.obj ⟨j + -1⟩))
    fun _ v => ⟨(0, v), rfl⟩

/-- **Lemma 4.2 (c)** for modules: 0 → M^ι(-1) → Ind Res M → M → 0. -/
theorem shortExact_counit (M : GradedModule K (n + 1)) :
    (ShortComplex.mk ((relation K n).app M) ((adjunction K n).counit.app M)
      (hom_ext fun j v => neg_add_cancel (M.timesU j v))).ShortExact := by
  refine shortExact _ (fun _ _ _ h => congrArg Prod.snd h) (fun j (v : M.obj ⟨j⟩ × M.obj ⟨j + -1⟩) => ?_)
    fun j (v : M.obj ⟨j⟩) => ⟨(v, 0), show v + M.timesU j 0 = v by simp⟩
  change v.1 + M.timesU j v.2 = 0 ↔ ∃ w, (-M.timesU j w, w) = v
  simp only [Prod.ext_iff, exists_eq_right, add_eq_zero_iff_eq_neg]
  exact eq_comm

end GradedModule

variable {K : Type} [Field K] {m n : ℕ}

/-- A natural short exact sequence, applied to each term of a complex, is a triangle. -/
theorem isTriangle_of_shortExact {F G H : GradedModule K n ⥤ GradedModule K m} [F.Additive] [G.Additive] [H.Additive]
    (α : F ⟶ G) (β : G ⟶ H) {zero : ∀ M, α.app M ≫ β.app M = 0} (exact : ∀ M, (ShortComplex.mk _ _ (zero M)).ShortExact)
    (X : CochainComplex (GradedModule K n) ℤ) :
    IsTriangle (Q.map ((NatTrans.mapHomologicalComplex α _).app X))
      (Q.map ((NatTrans.mapHomologicalComplex β _).app X)) :=
  .of_distinguished <| triangleOfSES_distinguished <| HomologicalComplex.shortExact_of_degreewise_shortExact
    (.mk ((NatTrans.mapHomologicalComplex α _).app X) ((NatTrans.mapHomologicalComplex β _).app X)
      (HomologicalComplex.hom_ext _ _ fun _ => zero _)) fun _ => exact _

namespace 𝒟

/-- **Lemma 4.2 (b).** -/
def adjunction : (Ind : 𝒟 K n ⥤ _) ⊣ Res :=
  let all := derivedAdjunction (GradedModule.adjunction K n)
  { unit.app X := ObjectProperty.homMk (all.unit.app X.obj)
    unit.naturality _ _ f := ObjectProperty.hom_ext _ (all.unit.naturality f.hom)
    counit.app E := ObjectProperty.homMk (all.counit.app E.obj)
    counit.naturality _ _ f := ObjectProperty.hom_ext _ (all.counit.naturality f.hom)
    left_triangle_components X := ObjectProperty.hom_ext _ (all.left_triangle_components X.obj)
    right_triangle_components E := ObjectProperty.hom_ext _ (all.right_triangle_components E.obj) }

/-- **Lemma 4.2 (a).** The unit has the cone X(-1). -/
theorem unit_triangle (X : 𝒟 K n) :
    ∃ p : Res.obj (Ind.obj X) ⟶ (twist (-1)).obj X, IsTriangle (adjunction.unit.app X) p := by
  obtain ⟨A, e₁, e₂, square⟩ := derivedAdjunction_unit (GradedModule.adjunction K n) X.obj
  have e₃ := ((twistFunctor K n (-1)).mapDerivedCategoryFactors.app A).symm ≪≫
    (twistFunctor K n (-1)).mapDerivedCategory.mapIso e₁
  have t := (isTriangle_of_shortExact _ (coefficient K n) shortExact_unit A).of_iso e₁ e₂ e₃ square
    (e₂.hom_inv_id_assoc _).symm
  exact ⟨ObjectProperty.homMk _, .of_map (ObjectProperty.ι _) t⟩

/-- **Lemma 4.2 (c).** The counit has the cocone E^ι(-1). -/
theorem counit_triangle (E : 𝒟 K (n + 1)) :
    ∃ κ : (twist (-1)).obj (negate.obj E) ⟶ Ind.obj (Res.obj E), IsTriangle κ (adjunction.counit.app E) := by
  obtain ⟨A, e₂, e₃, square⟩ := derivedAdjunction_counit (GradedModule.adjunction K n) E.obj
  have e₁ := ((compFactors (negateFunctor K n) (twistFunctor K _ (-1))).app A).symm ≪≫
    ((negateFunctor K n).mapDerivedCategory ⋙ (twistFunctor K _ (-1)).mapDerivedCategory).mapIso e₃
  have t := (isTriangle_of_shortExact (relation K n) _ shortExact_counit A).of_iso e₁ e₂ e₃
    (e₁.hom_inv_id_assoc _).symm square
  exact ⟨ObjectProperty.homMk _, .of_map (ObjectProperty.ι _) t⟩

theorem isZero_H_Res (E : 𝒟 K (n + 1)) (i : ℤ) : IsZero (H (Res.obj E) i) ↔ IsZero (E.H i) :=
  (homologyLift _ E i).isZero_iff.trans ((isZero_iff _).trans (E.H i).isZero_iff.symm)

end 𝒟

/-- **Lemma 4.2**, in the form in which the inductive step uses it. -/
def newVariable (σ : Parameters) (n : ℕ) : NewVariable σ.ϑ (𝒟 σ.K n) (𝒟 σ.K (n + 1)) where
  Res := 𝒟.Res
  Ind := 𝒟.Ind
  negate := 𝒟.negate
  isLE_Res := 𝒟.isLE_iff.trans (.trans (by simp only [𝒟.isZero_H_Res]) 𝒟.isLE_iff.symm)
  isGE_Res := 𝒟.isGE_iff.trans (.trans (by simp only [𝒟.isZero_H_Res]) 𝒟.isGE_iff.symm)
  Z_Res := charge_Res σ.ϑ
  Res_negate E := ObjectProperty.isoMk _ ((derivedCompIso (resNegate σ.K n)).app E.obj)
  Res_twist d E :=
    ObjectProperty.isoMk _ ((derivedCompIso (resTwist σ.K n d) ≪≫ (derivedCompIso (.refl _)).symm).app E.obj)
  adjunction := 𝒟.adjunction
  unit_triangle := 𝒟.unit_triangle
  counit_triangle := 𝒟.counit_triangle

end FourierGrowth
