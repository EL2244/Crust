import RelationGap.Definitions.Topology
import RelationGap.Background.Topology.Convex

/-!
# Singular chains as formal sums

Mathlib's group of singular chains is a coproduct of copies of ℤ, known by its universal property. To subdivide a chain or
to read off a coefficient, we write it as a finite sum of simplices. This file translates between the two.
-/

noncomputable section

open CategoryTheory
open Finsupp (single)

namespace RelationGap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

variable (X) in
/-- The finite integer combinations of continuous maps Δⁿ → X. -/
abbrev Chain (n : ℕ) : Type := C(Δ n, X) →₀ ℤ

/-- The boundary of a simplex is the alternating sum of its faces. -/
def boundary : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ fun σ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • single (σ.comp (face i)) 1

/-- The image of a chain under a continuous map. -/
def Chain.map (f : C(X, Y)) : Chain X n →ₗ[ℤ] Chain Y n := Finsupp.lmapDomain ℤ ℤ f.comp

variable (X) in
/-- The chains whose boundary is zero. -/
def cycles : (n : ℕ) → Submodule ℤ (Chain X n)
  | 0 => ⊤
  | _ + 1 => LinearMap.ker boundary

@[simp] theorem Chain.map_single (f : C(X, Y)) (σ : C(Δ n, X)) (m : ℤ) : Chain.map f (single σ m) = single (f.comp σ) m :=
  Finsupp.mapDomain_single

theorem boundary_single (σ : C(Δ (n + 1), X)) :
    boundary (single σ 1) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • single (σ.comp (face i)) 1 := by
  rw [boundary, Finsupp.linearCombination_single, one_smul]

/-! ## The translation -/

variable (X n) in
/-- Mathlib's singular simplices are the continuous maps Δⁿ → X. -/
private def simplices : (TopCat.toSSet.obj (.of X)).obj (.op (.mk n)) ≃ C(Δ n, X) :=
  (TopCat.toSSetObjEquiv (.of X) _).trans ((Δ.homeomorph n).symm.continuousMapCongr (.refl X))

private theorem δ_simplices_symm (σ : C(Δ (n + 1), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (.of X)).δ i ((simplices X (n + 1)).symm σ) = (simplices X n).symm (σ.comp (face i)) :=
  (TopCat.toSSetObjEquiv (.of X) _).injective (ContinuousMap.ext fun w => congrArg σ (Δ.homeomorph_symm_map i w))

/-- The copy of ℤ that belongs to a simplex. -/
private def summand (σ : C(Δ n, X)) : AddCommGrpCat.of ℤ ⟶ (singularChains.obj (.of X)).X n :=
  (TopCat.toSSet.obj (.of X)).ιChainComplex ((simplices X n).symm σ)

private def iso : AddCommGrpCat.of (Chain X n) ≅ (singularChains.obj (.of X)).X n :=
  let hom := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun σ : C(Δ n, X) => (summand σ).hom)
  let inv : (singularChains.obj (.of X)).X n ⟶ .of (Chain X n) :=
    Limits.Sigma.desc fun s => AddCommGrpCat.ofHom (Finsupp.singleAddHom (simplices X n s))
  have hhom (σ) : AddCommGrpCat.ofHom (Finsupp.singleAddHom σ) ≫ hom = summand σ :=
    AddCommGrpCat.hom_ext (Finsupp.liftAddHom_comp_single _ σ)
  have hinv (σ) : summand σ ≫ inv = AddCommGrpCat.ofHom (Finsupp.singleAddHom σ) :=
    (Limits.Sigma.ι_comp_desc ..).trans (by rw [Equiv.apply_symm_apply])
  { hom, inv
    hom_inv_id := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun σ =>
      congrArg AddCommGrpCat.Hom.hom ((hhom σ =≫ inv).trans (hinv σ))
    inv_hom_id := SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (.of X)) <|
      (simplices X n).symm.surjective.forall.2 fun σ => (hinv σ =≫ hom).trans (hhom σ) }

/-- Formal sums are the same as Mathlib's singular chains. -/
def Chain.equiv : Chain X n ≃+ (singularChains.obj (.of X)).X n := iso.addCommGroupIsoToAddEquiv

private theorem equiv_single (σ : C(Δ n, X)) : Chain.equiv (single σ 1) = summand σ 1 :=
  Finsupp.liftAddHom_apply_single ..

theorem Chain.equiv_boundary (z : Chain X (n + 1)) :
    equiv (boundary z) = (singularChains.obj (.of X)).d (n + 1) n (equiv z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ h h' => simp only [map_add, h, h']
  | single σ m =>
    have : summand σ ≫ (singularChains.obj (.of X)).d (n + 1) n =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • summand (σ.comp (face i)) :=
      (SSet.ιChainComplex_d ..).trans (by simp only [δ_simplices_symm]; rfl)
    rw [← Finsupp.smul_single_one]
    simp only [map_zsmul, boundary_single, map_sum, equiv_single, ← ConcreteCategory.comp_apply, this]
    exact congrArg (m • ·) (map_sum ((AddMonoidHom.eval 1).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom)
      (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) • summand (σ.comp (face i))) _).symm

theorem Chain.equiv_map (f : C(X, Y)) (z : Chain X n) :
    equiv (map f z) = (singularChains.map (TopCat.ofHom f)).f n (equiv z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ h h' => simp only [map_add, h, h']
  | single σ m =>
    have : summand σ ≫ (singularChains.map (TopCat.ofHom f)).f n = summand (f.comp σ) := SSet.ι_chainComplexMap_f ..
    rw [← Finsupp.smul_single_one]
    simp only [map_zsmul, map_single, equiv_single, ← ConcreteCategory.comp_apply, this]

@[simp] theorem boundary_boundary (z : Chain X (n + 2)) : boundary (boundary z) = 0 := Chain.equiv.injective <| by
  rw [Chain.equiv_boundary, Chain.equiv_boundary, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d, map_zero]
  rfl

variable (X n) in
/-- Homology is the group of cycles modulo the boundaries. -/
theorem exists_homologyClass :
    ∃ q : cycles X n →+ Homology X n, Function.Surjective q ∧ ∀ z, q z = 0 ↔ ∃ y, boundary y = z.1 := by
  let K := singularChains.obj (.of X)
  let S : ShortComplex Ab := .mk (K.d (n + 1) n) (K.d n (n - 1)) (K.d_comp_d ..)
  have e : S.g.hom.ker ⧸ S.abToCycles.range ≃+ Homology X n :=
    (K.homologyIsoSc' (n + 1) n (n - 1) (by simp) (by cases n <;> simp) ≪≫ S.abHomologyIso).symm.addCommGroupIsoToAddEquiv
  have cycle (z : Chain X n) : z ∈ cycles X n ↔ K.d n (n - 1) (Chain.equiv z) = 0 := by
    cases n with
    | zero => exact iff_of_true trivial (by rw [K.shape _ _ (by simp)]; rfl)
    | succ n => exact Chain.equiv.map_eq_zero_iff.symm.trans (Chain.equiv_boundary z).congr_left
  let ι : cycles X n ≃+ S.g.hom.ker :=
    ⟨Chain.equiv.toEquiv.subtypeEquiv cycle, fun _ _ => Subtype.ext (map_add Chain.equiv _ _)⟩
  refine ⟨e.toAddMonoidHom.comp ((QuotientAddGroup.mk' _).comp ι.toAddMonoidHom),
    e.surjective.comp (QuotientAddGroup.mk_surjective.comp ι.surjective), fun z => ?_⟩
  refine e.map_eq_zero_iff.trans <| (QuotientAddGroup.eq_zero_iff _).trans <| Chain.equiv.surjective.exists.trans ?_
  exact exists_congr fun y =>
    Subtype.ext_iff.trans ((Chain.equiv_boundary y).congr_left.symm.trans Chain.equiv.injective.eq_iff)

end RelationGap
