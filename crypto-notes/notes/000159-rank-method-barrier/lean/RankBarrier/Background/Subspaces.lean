import Shared.LinearAlgebra.Subspaces

/-! # Facts about subspaces: lifts, induced maps and direct sums -/

namespace RankBarrier

open Module

variable {K V V' ι ν : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Preimages in a subspace can be chosen linearly. -/
theorem exists_linear_lift (f : V →ₗ[K] V') (S : Submodule K V) :
    ∃ lift : S.map f →ₗ[K] V, (∀ y, lift y ∈ S) ∧ ∀ y, f (lift y) = y := by
  obtain ⟨g, hg⟩ := (f.submoduleMap S).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (f.submoduleMap_surjective S))
  exact ⟨S.subtype ∘ₗ g, fun y => (g y).2, fun y => congrArg Subtype.val (LinearMap.congr_fun hg y)⟩

/-- The map from `S` to the quotient by `T` that `f` induces has kernel `S ∩ f⁻¹T` and image `(T + fS) / T`. -/
theorem finrank_sup_map_add_finrank_inf_comap [FiniteDimensional K V] (f : V →ₗ[K] V) (S T : Submodule K V) :
    finrank K (T ⊔ S.map f : Submodule K V) + finrank K (S ⊓ T.comap f : Submodule K V) = finrank K S + finrank K T := by
  have image : (S ⊓ T.comap f).map f = T ⊓ S.map f := le_antisymm (fun _ ⟨x, h, e⟩ => e ▸ ⟨h.2, x, h.1, rfl⟩) <| by
    rintro _ ⟨hT, x, hS, rfl⟩
    exact ⟨x, ⟨hS, hT⟩, rfl⟩
  have kernel : LinearMap.ker f ≤ T.comap f := Submodule.comap_mono bot_le
  have := Submodule.finrank_map_add_finrank_inf_ker f (S ⊓ T.comap f)
  rw [image, inf_assoc, inf_of_le_right kernel] at this
  have := Submodule.finrank_map_add_finrank_inf_ker f S
  have := Submodule.finrank_sup_add_finrank_inf_eq T (S.map f)
  omega

/-- The direct sum of a family of subspaces, in coordinates. -/
def blockSum (G : ι → Submodule K (ν → K)) : Submodule K (ι × ν → K) where
  carrier := {u | ∀ j, (fun i => u (j, i)) ∈ G j}
  zero_mem' j := (G j).zero_mem
  add_mem' hu hv j := (G j).add_mem (hu j) (hv j)
  smul_mem' c _ hu j := (G j).smul_mem c (hu j)

theorem finrank_blockSum [Fintype ι] [Fintype ν] (G : ι → Submodule K (ν → K)) :
    finrank K (blockSum G) = ∑ j, finrank K (G j) := by
  let e : blockSum G ≃ₗ[K] ∀ j, G j :=
    { toFun := fun u j => ⟨_, u.2 j⟩
      invFun := fun u => ⟨fun x => (u x.1).1 x.2, fun j => (u j).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]

/-- The direct sum of a family of linear maps. -/
def blockMap (f : ι → (ν → K) →ₗ[K] ν → K) : (ι × ν → K) →ₗ[K] ι × ν → K :=
  .pi fun x => .proj x.2 ∘ₗ f x.1 ∘ₗ .funLeft K K (x.1, ·)

end RankBarrier
