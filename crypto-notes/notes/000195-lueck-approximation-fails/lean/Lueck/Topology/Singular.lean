import Lueck.Definitions.Covers
import Lueck.Topology.AcyclicCarriers

/-!
# Singular chains

The singular simplices of a space form a Δ-set whose homology is Mathlib's singular homology. By homotopy invariance it
is acyclic if the space is contractible.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp

namespace Lueck

/-- The standard simplex of dimension `n`. -/
abbrev Δ (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

/-- The same simplex as the weights of convex combinations, on which Mathlib defines its singular simplices. -/
def Δ.homeomorph (n : ℕ) : Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ Δ n where
  toFun w := ⟨w.weights, w.nonneg, by simpa [sum_fintype] using w.total⟩
  invFun t := ⟨equivFunOnFinite.symm t, t.2.1, by simp [sum_fintype]⟩
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  continuous_toFun := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.subtype_mk _
  continuous_invFun := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.2 continuous_subtype_val

theorem Δ.homeomorph_symm_map {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (t : Δ m) :
    (Δ.homeomorph n).symm (stdSimplex.map f t) = ((Δ.homeomorph m).symm t).map f := by
  ext; rfl

variable (X : Type) [TopologicalSpace X] (k : Type) [Field k]

/-- The singular simplices of a space. -/
@[reducible] def singular : DeltaSet where
  Simplex n := C(Δ n, X)
  face i σ := σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩
  face_face σ h := by ext t; simp [stdSimplex.map_comp_apply, succAbove_comp_succAbove h]

/-- Mathlib's singular chains are a coproduct of copies of `k`, and so are the finitely supported functions. -/
def singularChainsIso :
    (TopCat.toSSet.obj (.of X)).chainComplex (ModuleCat.of k k) ≅ (singular X).chainComplex k :=
  let S := TopCat.toSSet.obj (.of X)
  let e (n : ℕ) : S.obj (.op (.mk n)) ≃ C(Δ n, X) :=
    (TopCat.toSSetObjEquiv _ _).trans ((Δ.homeomorph n).continuousMapCongr (.refl X))
  let iso (n : ℕ) : (S.chainComplex (ModuleCat.of k k)).X n ≅ .of k (C(Δ n, X) →₀ k) :=
    (S.isColimitChainComplexXCofan _ n).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit k k _) ≪≫
      (Finsupp.domLCongr (e n)).toModuleIso
  have simplex (n σ) : S.ιChainComplex σ ≫ (iso n).hom = ModuleCat.ofHom (lsingle (e n σ)) :=
    ((S.isColimitChainComplexXCofan _ n).comp_coconePointUniqueUpToIso_hom_assoc _ ⟨σ⟩ _).trans
      (ModuleCat.hom_ext (LinearMap.ext (domLCongr_single (R := k) (e n) σ)))
  have commutes (n) : (iso (n + 1)).hom ≫ ModuleCat.ofHom ((singular X).boundary k n) =
      (S.chainComplex _).d (n + 1) n ≫ (iso n).hom := SSet.chainComplex_hom_ext fun σ => by
    have face (i) : e n (S.δ i σ) = (singular X).face i (e (n + 1) σ) := ContinuousMap.ext fun t =>
      congrArg (TopCat.toSSetObjEquiv _ _ σ) (Δ.homeomorph_symm_map i.succAbove t).symm
    rw [← Category.assoc, simplex, S.ιChainComplex_d_assoc, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, simplex, face]
    ext : 2
    simp [DeltaSet.boundary]
  HomologicalComplex.Hom.isoOfComponents iso <| by
    rintro _ n rfl
    exact (congrArg _ ((singular X).chainComplex_d k n)).trans (commutes n)

theorem betti_eq_singular (X : TopCat.{0}) (n : ℕ) : betti k n X = (singular X).betti k n :=
  (HomologicalComplex.homologyMapIso (singularChainsIso X k) n).toLinearEquiv.finrank_eq

/-- In a path-connected space, the difference of two vertices is a boundary. -/
theorem sub_mem_boundaries [PathConnectedSpace X] (σ τ : C(Δ 0, X)) :
    single σ 1 - single τ 1 ∈ (singular X).boundaries k 0 := by
  let γ := PathConnectedSpace.somePath (τ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 0))
  let edge : C(Δ 1, X) := γ.extend.comp ⟨fun t => t 1, (continuous_apply 1).comp continuous_subtype_val⟩
  have ends : (singular X).face 0 edge = σ ∧ (singular X).face 1 edge = τ := by
    constructor <;> ext t <;> obtain rfl := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) t (stdSimplex.vertex 0) <;>
      simp [edge]
  exact ⟨single edge 1, by rw [DeltaSet.boundary_single, Fin.sum_univ_two, ends.1, ends.2]; simp [sub_eq_add_neg]⟩

/-- The identity of a contractible space factors through a point up to homotopy, so its higher homology vanishes. -/
theorem isZero_singularHomology [ContractibleSpace X] (n : ℕ) :
    Limits.IsZero (((singularHomologyFunctor _ (n + 1)).obj (ModuleCat.of k k)).obj (.of X)) := by
  let H : TopCat.{0} ⥤ _ := (singularHomologyFunctor _ (n + 1)).obj (ModuleCat.of k k)
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  have factors : H.map (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) = H.map (𝟙 _) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (by exact e.left_inv.some) _ _
  have point : Limits.IsZero (H.obj (.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ n.succ_ne_zero
  rw [H.map_comp, H.map_id, point.eq_zero_of_src (H.map _), Limits.comp_zero] at factors
  exact (Limits.IsZero.iff_id_eq_zero _).2 factors.symm

/-- A contractible space is acyclic. -/
theorem acyclic_singular [ContractibleSpace X] : (singular X).AcyclicOn k fun _ => .univ := by
  let τ : C(Δ 0, X) := .const _ (Classical.arbitrary X)
  refine ⟨⟨τ, trivial⟩, fun n z mem cycle => ?_⟩
  suffices z ∈ (singular X).boundaries k n by simpa using this
  obtain _ | n := n
  · let collapse := ((singular X).augmentation k).smulRight (single τ (1 : k))
    have := map_mem_of_supported (.id - collapse) (W := (singular X).boundaries k 0) mem fun σ _ => by
      simpa [collapse, DeltaSet.augmentation] using sub_mem_boundaries X k σ τ
    simpa [collapse, LinearMap.mem_ker.1 cycle] using this
  · have exact := ((HomologicalComplex.exactAt_iff_isZero_homology ..).2 (isZero_singularHomology X k n)).of_iso
      (singularChainsIso X k)
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)] at exact
    have d (n) := congrArg ModuleCat.Hom.hom ((singular X).chainComplex_d k n)
    obtain ⟨c, fills⟩ := (ShortComplex.moduleCat_exact_iff _).1 exact z ((LinearMap.congr_fun (d n) z).trans cycle)
    exact ⟨c, (LinearMap.congr_fun (d (n + 1)) c).symm.trans fills⟩

end Lueck
