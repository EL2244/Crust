import Mathlib

/-!
# Fixed vectors of a `p`-group in characteristic `p`
-/

open Module

namespace Lueck

variable {k V P : Type*} [Field k] [AddCommGroup V] [Module k V] [Group P] (ρ : Representation k P V)

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Finite P] (hP : IsPGroup p P)

include hP

/-- Every nonzero invariant subspace contains a nonzero fixed vector. The combinations of one orbit over the prime field
form a finite set whose size is divisible by `p`, so zero cannot be its only fixed point. -/
theorem exists_fixed_ne_zero {W : Submodule k V} {v : V} (hv : v ≠ 0) (hW : ∀ g, ρ g v ∈ W) :
    ∃ w ∈ W, w ≠ 0 ∧ w ∈ ρ.invariants := by
  classical
  have := Fintype.ofFinite P
  let cast := ZMod.castHom (dvd_refl p) k
  let combine : (P → ZMod p) →+ V :=
    .mk' (fun c => ∑ g, cast (c g) • ρ g v) fun c c' => by
      simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  let B := combine.range
  have : Finite B := Finite.of_surjective _ combine.rangeRestrict_surjective
  have invariant (g : P) : ∀ w ∈ B, ρ g w ∈ B := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun x => c (g⁻¹ * x), ?_⟩
    show ∑ x, cast (c (g⁻¹ * x)) • ρ x v = ρ g (∑ x, cast (c x) • ρ x v)
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    simp
  let _ : MulAction P B :=
    { smul g w := ⟨ρ g w, invariant g w w.2⟩
      one_smul w := Subtype.ext (show ρ 1 w = w by simp)
      mul_smul g g' w := Subtype.ext (show ρ (g * g') w = ρ g (ρ g' w) by simp) }
  have hvB : v ∈ B := ⟨fun g => if g = 1 then 1 else 0, by simp [combine, apply_ite cast, ite_smul]⟩
  have divisible : p ∣ Nat.card B := by
    have zero : Nat.card B • v = 0 := congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨v, hvB⟩ : B)))
    rw [← Nat.cast_smul_eq_nsmul k, smul_eq_zero] at zero
    exact (CharP.cast_eq_zero_iff k p _).1 (zero.resolve_right hv)
  obtain ⟨⟨_, c, rfl⟩, fixed, ne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point B divisible (a := 0)
    fun g => Subtype.ext (map_zero (ρ g))
  exact ⟨combine c, W.sum_mem fun g _ => W.smul_mem _ (hW g), fun e => ne (Subtype.ext e.symm),
    fun g => congrArg Subtype.val (fixed g)⟩

/-- The fixed vectors make up at least a fraction `1 / |P|` of the dimension. Indeed a vector is determined by the
projections of its `|P|` translates to the space of fixed vectors. -/
theorem finrank_le_card_mul_finrank_invariants [FiniteDimensional k V] :
    finrank k V ≤ Nat.card P * finrank k ρ.invariants := by
  have := Fintype.ofFinite P
  obtain ⟨project, hproject⟩ := ρ.invariants.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let record : V →ₗ[k] P → ρ.invariants := LinearMap.pi fun g => project ∘ₗ ρ g
  have injective : Function.Injective record := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun ne => ?_
    obtain ⟨w, hw, hw0, fixed⟩ := exists_fixed_ne_zero ρ hP (W := LinearMap.ker record) ne fun g =>
      funext fun x => by simpa [record] using congrFun hv (x * g)
    have zero : project w = 0 := by simpa [record] using congrFun (LinearMap.mem_ker.1 hw) 1
    exact hw0 (congrArg Subtype.val ((LinearMap.congr_fun hproject ⟨w, fixed⟩).symm.trans zero))
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective injective

end Lueck
