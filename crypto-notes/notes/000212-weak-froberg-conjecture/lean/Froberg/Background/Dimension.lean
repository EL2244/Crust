import Froberg.Definitions
import Shared.LinearAlgebra.Subspaces
/-!
# Dimensions of quotients

Almost every estimate in the paper bounds a quotient from above by exhibiting maps whose images span it.
This file turns that kind of argument into lemmas about `dimModulo`.
-/
namespace Froberg
open Module Submodule

variable {F M M' : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

theorem dimModulo_add_finrank_inf (V N : Submodule F M) [FiniteDimensional F V] :
    dimModulo V N + finrank F (V ⊓ N : Submodule F M) = finrank F V := by
  have h := finrank_map_add_finrank_inf_ker N.mkQ V
  rwa [ker_mkQ] at h

theorem dimModulo_le_finrank (V N : Submodule F M) [FiniteDimensional F V] : dimModulo V N ≤ finrank F V :=
  Nat.le.intro (dimModulo_add_finrank_inf V N)

/-- Only the part of `N` that lies in `V` matters, and more of it leaves a smaller quotient. -/
theorem dimModulo_anti {V N N' : Submodule F M} [FiniteDimensional F V] (h : ∀ v ∈ V, v ∈ N → v ∈ N') :
    dimModulo V N' ≤ dimModulo V N := by
  have := dimModulo_add_finrank_inf V N
  have := dimModulo_add_finrank_inf V N'
  have := finrank_mono (show V ⊓ N ≤ V ⊓ N' from fun v hv => ⟨hv.1, h v hv.1 hv.2⟩)
  omega

theorem dimModulo_eq_finrank {V N : Submodule F M} [FiniteDimensional F V] (h : ∀ v ∈ V, v ∈ N → v = 0) :
    dimModulo V N = finrank F V := by
  have h0 : V ⊓ N = ⊥ := eq_bot_iff.2 fun v hv => (mem_bot F).2 (h v hv.1 hv.2)
  have := dimModulo_add_finrank_inf V N
  rwa [h0, finrank_bot] at this

theorem dimModulo_eq_zero_iff {V N : Submodule F M} [FiniteDimensional F V] : dimModulo V N = 0 ↔ V ≤ N := by
  have h := dimModulo_add_finrank_inf V N
  refine ⟨fun h0 => inf_eq_left.1 (eq_of_le_of_finrank_le inf_le_left (by omega)), fun hle => ?_⟩
  rw [inf_eq_left.2 hle] at h
  omega

/-- If `U` spans `V` modulo `N`, then the quotient is no larger than `U`. -/
theorem dimModulo_le_of_le_sup {V N U : Submodule F M} [FiniteDimensional F U] (h : V ≤ U ⊔ N) :
    dimModulo V N ≤ finrank F U := by
  refine (finrank_mono (?_ : V.map N.mkQ ≤ U.map N.mkQ)).trans (finrank_map_le _ _)
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.1 (h hv)
  exact ⟨u, hu, by rw [map_add, show N.mkQ w = 0 from (Quotient.mk_eq_zero N).2 hw, add_zero]⟩

/-- Some subspace attains that bound. -/
theorem exists_complement (V N : Submodule F M) [FiniteDimensional F V] :
    ∃ U ≤ V, FiniteDimensional F U ∧ finrank F U = dimModulo V N ∧ V ≤ U ⊔ V ⊓ N := by
  obtain ⟨U, hU, hd, hs⟩ := exists_disjoint_sup_eq (inf_le_left : V ⊓ N ≤ V)
  have : FiniteDimensional F U := finiteDimensional_of_le hU
  have h := finrank_sup_of_disjoint hd
  have := dimModulo_add_finrank_inf V N
  rw [hs] at h
  exact ⟨U, hU, inferInstance, by omega, by rw [sup_comm, hs]⟩

/-- A quotient may be taken in two steps. -/
theorem dimModulo_le_add (V W N : Submodule F M) [FiniteDimensional F V] [FiniteDimensional F W] :
    dimModulo V N ≤ dimModulo V W + dimModulo W N := by
  obtain ⟨U, -, _, hU, hV⟩ := exists_complement V W
  obtain ⟨U', -, _, hU', hW⟩ := exists_complement W N
  rw [← hU, ← hU']
  refine (dimModulo_le_of_le_sup (U := U ⊔ U') ?_).trans (finrank_add_le_finrank_add_finrank U U')
  rw [sup_assoc]
  exact hV.trans (sup_le_sup_left (inf_le_right.trans (hW.trans (sup_le_sup_left inf_le_right _))) _)

/-- **Counting by maps.** If the maps `θ c` factor through the quotients `V c / N c`, and their images span
`V' / N'`, then the dimensions of these quotients add up to at least that of `V' / N'`. -/
theorem dimModulo_le_sum {κ : Type*} (s : Finset κ) (θ : κ → M →ₗ[F] M') (V N : κ → Submodule F M)
    [∀ c, FiniteDimensional F (V c)] {V' N' : Submodule F M'}
    (factors : ∀ c ∈ s, ∀ v ∈ V c, v ∈ N c → θ c v ∈ N')
    (spans : ∀ E : Submodule F M', N' ≤ E → (∀ c ∈ s, ∀ v ∈ V c, θ c v ∈ E) → V' ≤ E) :
    dimModulo V' N' ≤ ∑ c ∈ s, dimModulo (V c) (N c) := by
  choose U _ _ hU hV using fun c => exists_complement (V c) (N c)
  let Θ : (∀ c : s, U c) →ₗ[F] M' := ∑ c : s, θ c ∘ₗ (U c).subtype ∘ₗ .proj c
  calc dimModulo V' N' ≤ finrank F (LinearMap.range Θ) := by
        classical
        refine dimModulo_le_of_le_sup (spans _ le_sup_right fun c hc v hv => ?_)
        obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.1 (hV c hv)
        rw [map_add]
        refine add_mem_sup ⟨Pi.single ⟨c, hc⟩ ⟨u, hu⟩, ?_⟩ (factors c hc w hw.1 hw.2)
        rw [LinearMap.sum_apply, Fintype.sum_eq_single ⟨c, hc⟩ fun c' h => by simp [h]]
        simp
    _ ≤ finrank F (∀ c : s, U c) := LinearMap.finrank_range_le Θ
    _ = _ := by rw [finrank_pi_fintype, ← Finset.sum_coe_sort s]; simp only [hU]

/-- The same for a single map, which may also extend the field of scalars. -/
theorem dimModulo_le_of_map {K M' : Type*} [Field K] [AddCommGroup M'] [Module K M'] {σ : F →+* K}
    (θ : M →ₛₗ[σ] M') {V N : Submodule F M} [FiniteDimensional F V] {V' N' : Submodule K M'}
    (factors : ∀ v ∈ V, v ∈ N → θ v ∈ N')
    (spans : ∀ E : Submodule K M', N' ≤ E → (∀ v ∈ V, θ v ∈ E) → V' ≤ E) :
    dimModulo V' N' ≤ dimModulo V N := by
  obtain ⟨U, -, _, hU, hV⟩ := exists_complement V N
  let b := finBasis F U
  have : FiniteDimensional K (span K (Set.range fun k => θ (b k))) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  calc dimModulo V' N' ≤ finrank K (span K (Set.range fun k => θ (b k))) := by
        refine dimModulo_le_of_le_sup (spans _ le_sup_right fun v hv => ?_)
        obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.1 (hV hv)
        rw [map_add]
        refine add_mem_sup ?_ (factors w hw.1 hw.2)
        rw [show u = U.subtype ⟨u, hu⟩ from rfl, ← b.sum_repr ⟨u, hu⟩, map_sum, map_sum]
        refine sum_mem fun k _ => ?_
        rw [map_smul, map_smulₛₗ]
        exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
    _ ≤ Fintype.card (Fin (finrank F U)) := finrank_range_le_card _
    _ = _ := by rw [Fintype.card_fin, hU]

/-! ## Direct sums of subspaces -/

/-- The direct sum of two subspaces consists of the pairs of their elements. -/
def submoduleProdEquiv (V : Submodule F M) (V' : Submodule F M') : V.prod V' ≃ₗ[F] V × V' where
  toFun v := (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
  invFun v := ⟨(v.1, v.2), v.1.2, v.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance (V : Submodule F M) (V' : Submodule F M') [FiniteDimensional F V] [FiniteDimensional F V'] :
    FiniteDimensional F (V.prod V') := Module.Finite.equiv (submoduleProdEquiv V V').symm

theorem finrank_submodule_prod (V : Submodule F M) (V' : Submodule F M') [FiniteDimensional F V]
    [FiniteDimensional F V'] : finrank F (V.prod V') = finrank F V + finrank F V' :=
  (submoduleProdEquiv V V').finrank_eq.trans finrank_prod

section
variable {ι : Type*}

/-- The vectors with all their entries in `V`. -/
def vectors (ι : Type*) (V : Submodule F M) : Submodule F (ι → M) := .pi Set.univ fun _ => V

@[simp] theorem mem_vectors {V : Submodule F M} {v : ι → M} : v ∈ vectors ι V ↔ ∀ k, v k ∈ V :=
  ⟨fun h k => h k trivial, fun h k _ => h k⟩

theorem single_mem_vectors [DecidableEq ι] {V : Submodule F M} (k : ι) {v : M} (hv : v ∈ V) :
    Pi.single k v ∈ vectors ι V :=
  mem_vectors.2 fun l => by by_cases h : l = k <;> simp [h, hv]

theorem vectors_le [Fintype ι] [DecidableEq ι] {V : Submodule F M} {E : Submodule F (ι → M)}
    (h : ∀ k, ∀ v ∈ V, Pi.single k v ∈ E) : vectors ι V ≤ E := fun v hv =>
  Finset.univ_sum_single v ▸ sum_mem fun k _ => h k _ (mem_vectors.1 hv k)

/-- These vectors are the families of elements of `V`. -/
def vectorsEquiv (ι : Type*) (V : Submodule F M) : vectors ι V ≃ₗ[F] (ι → V) where
  toFun v k := ⟨v.1 k, mem_vectors.1 v.2 k⟩
  invFun v := ⟨fun k => v k, mem_vectors.2 fun k => (v k).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype ι] (V : Submodule F M) [FiniteDimensional F V] : FiniteDimensional F (vectors ι V) :=
  Module.Finite.equiv (vectorsEquiv ι V).symm

theorem finrank_vectors [Fintype ι] (V : Submodule F M) [FiniteDimensional F V] :
    finrank F (vectors ι V) = Fintype.card ι * finrank F V := by
  simp [(vectorsEquiv ι V).finrank_eq, finrank_pi_fintype]
end

end Froberg
