import RelationGap.Background.FundamentalGroup.Basic
import RelationGap.Background.Homology.Chains

/-!
# H₀ and H₁ of a path-connected space

H₀ is ℤ, and H₁ is the abelianization of the fundamental group.
-/

noncomputable section

open Finsupp (single)
open Multiplicative (ofAdd)

namespace RelationGap

variable {X Γ : Type} [TopologicalSpace X] [Group Γ]

private theorem boundary_toEdge {x y : X} (γ : Path x y) :
    boundary (single γ.toEdge 1) = single (.const _ y) 1 - single (.const _ x) 1 := by
  rw [Path.toEdge, boundary_edge, γ.coe_toContinuousMap, γ.source, γ.target]

theorem HasFundamentalGroup.homology_zero (h : HasFundamentalGroup X Γ) : Nonempty (Homology X 0 ≃+ ℤ) :=
  have := h.1
  ⟨(CategoryTheory.asIso ((TopCat.of X).singularHomology₀ε (AddCommGrpCat.of ℤ))).addCommGroupIsoToAddEquiv⟩

/-- The class of a 1-chain modulo the boundaries. -/
private def cls : Chain X 1 →ₗ[ℤ] Chain X 1 ⧸ LinearMap.range (boundary (X := X) (n := 1)) := Submodule.mkQ _

private theorem cls_eq_zero {z : Chain X 1} : cls z = 0 ↔ z ∈ LinearMap.range boundary := Submodule.Quotient.mk_eq_zero _

private theorem isCocycle_cls : IsCocycle (.univ : Set X) fun σ => ofAdd (cls (single σ 1)) := fun σ _ => by
  have := cls_eq_zero.2 ⟨single σ 1, boundary_single_two σ⟩
  rw [← ofAdd_add]
  refine congrArg ofAdd (eq_of_sub_eq_zero (Eq.trans ?_ this)).symm
  simp only [map_add, map_sub]
  abel

/-- Every 1-cycle is homologous to a loop. Each edge is closed up by paths to the base point, and these paths cancel. -/
private theorem exists_loop [PathConnectedSpace X] (x : X) {z : Chain X 1} (hz : boundary z = 0) :
    ∃ γ : Path x x, cls (single γ.toEdge 1) = cls z := by
  have hc := isCocycle_cls (X := X)
  obtain ⟨χ, hχ⟩ := hc.exists_hom x
  have δ (y : X) : Path x y := PathConnectedSpace.somePath x y
  let D : Chain X 0 →ₗ[ℤ] Chain X 1 := Finsupp.linearCombination ℤ fun τ => single (δ (τ (vertex 0))).toEdge 1
  have edge (σ : C(Δ 1, X)) : ∃ g, χ g = ofAdd (cls (single σ 1 - D (boundary (single σ 1)))) := by
    refine ⟨loopClass (((δ _).trans (.ofEdge σ rfl rfl)).trans (δ _).symm), ?_⟩
    have back := ((hc.trans _ _).symm.trans (hc.homotopic (.symm_trans (δ (σ (vertex 1)))))).trans (hc.const trivial)
    rw [hχ, hc.trans, hc.trans, eq_inv_of_mul_eq_one_left back, Path.toEdge_ofEdge, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
    simp only [boundary_single_one, D, map_sub, Finsupp.linearCombination_single, one_smul, ContinuousMap.const_apply]
    exact congrArg ofAdd (by abel)
  have chain (z : Chain X 1) : ofAdd ((cls ∘ₗ (.id - D ∘ₗ boundary)) z) ∈ χ.range := by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact one_mem _
    | add y z hy hz => rw [map_add]; exact mul_mem hy hz
    | single σ m => rw [← Finsupp.smul_single_one, map_smul]; exact zpow_mem (K := χ.range) (edge σ) m
  obtain ⟨γ, hγ⟩ := loopClass_surjective.exists.1 (chain z)
  exact ⟨γ, by simpa [hχ, hz] using hγ⟩

/-- **Hurewicz's theorem in degree one.** -/
theorem HasFundamentalGroup.homology_one (h : HasFundamentalGroup X Γ) :
    Nonempty (Homology X 1 ≃+ Additive (Abelianization Γ)) := by
  obtain ⟨_, x, ⟨e⟩⟩ := h
  obtain ⟨θ, hθ, hloop⟩ := exists_tautological x
  -- The map from loops to the abelianization extends to all 1-chains, and kills the boundaries.
  let f : Chain X 1 →ₗ[ℤ] Additive (Abelianization (FundamentalGroup X x)) :=
    Finsupp.linearCombination ℤ fun σ => .ofMul (.of (θ σ))
  have loop (γ : Path x x) : f (single γ.toEdge 1) = .ofMul (.of (loopClass γ)) := by simp [f, hloop]
  have kills {z} (hz : cls z = 0) : f z = 0 := by
    obtain ⟨y, rfl⟩ := cls_eq_zero.1 hz
    exact apply_eq_of_single (f ∘ₗ boundary) 0 y fun σ => by
      simp [f, boundary_single_two, hθ σ fun _ => trivial, -CategoryTheory.End.mul_def]
  -- A loop that it kills is a product of commutators, and so it is a boundary.
  have only {z} (hz : boundary z = 0) (hf : f z = 0) : cls z = 0 := by
    obtain ⟨γ, hγ⟩ := exists_loop x hz
    obtain ⟨χ, hχ⟩ := isCocycle_cls.exists_hom x
    have := kills (z := single γ.toEdge 1 - z) (by rw [map_sub, hγ, sub_self])
    rw [map_sub, loop, hf, sub_zero, ofMul_eq_zero] at this
    simpa [hχ, hγ] using congrArg (Abelianization.lift χ) this
  let f' := (f ∘ₗ (cycles X 1).subtype).toAddMonoidHom
  have onto' : Function.Surjective f' := (QuotientGroup.mk_surjective.comp loopClass_surjective).forall.2 fun γ =>
    ⟨⟨single γ.toEdge 1, (boundary_toEdge γ).trans (sub_self _)⟩, loop γ⟩
  obtain ⟨q, onto, ker⟩ := exists_homologyClass X 1
  have same : q.ker = f'.ker := AddSubgroup.ext fun z => (ker z).trans (cls_eq_zero.symm.trans ⟨kills, only z.2⟩)
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective q onto).symm.trans <|
    (QuotientAddGroup.liftEquiv _ onto' same).trans e.abelianizationCongr.toAdditive⟩

end RelationGap
