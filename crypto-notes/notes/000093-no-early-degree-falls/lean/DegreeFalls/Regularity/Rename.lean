import DegreeFalls.Regularity.Syzygies

/-!
# Regularity does not depend on the names of the variables
-/

namespace DegreeFalls
open Finset Λ

variable {k V W G ι : Type} [CommRing k] [AddCommMonoid G] {φ : V → W} {w : V → G} {w' : W → G} {δ : ι → G} {T : Set G}
  {f : ι → Λ k V} {S : Finset ι}

theorem rename_mem_piece (degrees : ∀ v, w' (φ v) = w v) {u : Λ k V} (hu : u ∈ piece k w T) :
    rename φ u ∈ piece k w' T := by
  have each (v : V) : rename φ (var v) ∈ forms k w' (w v) := by
    rw [rename_var, ← degrees]
    exact var_mem_forms w' _
  refine map_mem_of_supported (rename φ).toLinearMap hu fun s (hs : ∑ v ∈ s, w v ∈ T) => ?_
  rw [AlgHom.toLinearMap_apply, monomial, map_prod]
  exact piece_mono (Set.singleton_subset_iff.2 hs) (prod_mem_forms each s)

/-- Variables that do not occur in the forms can be dropped. -/
theorem Regular.of_rename (injective : Function.Injective φ) (degrees : ∀ v, w' (φ v) = w v)
    (reg : Regular w' δ T ⊥ (fun i => rename φ (f i)) S) : Regular w δ T ⊥ f S := by
  let π : Λ k W →ₐ[k] Λ k V := lift (Function.extend φ var 0) fun x => by
    by_cases h : ∃ v, φ v = x
    · obtain ⟨v, rfl⟩ := h
      rw [injective.extend_apply, var_mul_self]
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero]
  have retract : π.comp (rename φ) = .id k _ := algHom_ext fun v => by simp [π, injective.extend_apply]
  exact Regular.of_retract (rename φ).toRingHom π.toRingHom.toAddMonoidHom reg (map_one π)
    (fun u v => (map_mul π _ _).trans (congrArg _ (AlgHom.congr_fun retract v))) (by simp) (by simp)
    fun _ _ => rename_mem_piece degrees

theorem Regular.rename_equiv (reg : Regular w δ T ⊥ f S) (e : V ≃ W) (degrees : ∀ v, w (e.symm v) = w' v) :
    Regular w' δ T ⊥ (fun i => rename e (f i)) S := by
  have cancel (u : Λ k V) : rename e.symm (rename e u) = u :=
    AlgHom.congr_fun (algHom_ext (φ := (rename e.symm).comp (rename e)) (ψ := .id k _) (by simp)) u
  exact .of_rename e.symm.injective degrees (by simpa only [cancel] using reg)

end DegreeFalls
