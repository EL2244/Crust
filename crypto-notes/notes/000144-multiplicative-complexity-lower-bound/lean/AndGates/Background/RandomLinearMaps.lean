import AndGates.Background.Subspaces
import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.Basic

/-! # Union bounds, and random vectors and linear maps over the field with two elements -/

namespace AndGates

open Module

section UnionBounds

variable {α ι : Type} [Finite ι] (μ : Law α) {E : ι → α → Prop}

theorem union_bound {ε : ℝ} (rare : ∀ i, μ.pr (E i) ≤ ε) : (μ.pr fun ω => ∃ i, E i ω) ≤ Nat.card ι * ε := by
  have := Fintype.ofFinite ι
  simpa using μ.pr_exists_le_card_mul_const rare

/-- The probabilistic method: if there are few bad events and each is rare, then some outcome avoids them all. -/
theorem avoid_all {a b : ℕ} (few : Nat.card ι * 2 ^ a < 2 ^ b) (rare : ∀ i, μ.pr (E i) ≤ 2 ^ a / 2 ^ b) :
    ∃ ω, ∀ i, ¬E i ω := by
  have := Fintype.ofFinite ι
  refine μ.exists_forall_not ((Finset.sum_le_sum fun i _ => rare i).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_div_assoc,
    div_lt_one (by positivity)]
  exact_mod_cast few

end UnionBounds

theorem mul_two_pow_lt {N e a b : ℕ} (hN : N ≤ 2 ^ e) (lt : e + a < b) : N * 2 ^ a < 2 ^ b :=
  (Nat.mul_le_mul_right _ hN).trans_lt (pow_add 2 e a ▸ Nat.pow_lt_pow_right one_lt_two lt)

variable {X Y : Type} [AddCommGroup X] [Module 𝔽₂ X] [Finite X] [AddCommGroup Y] [Module 𝔽₂ Y] [Finite Y]

theorem pr_mem_submodule (W : Submodule 𝔽₂ X) : (unif X).pr (· ∈ W) = 2 ^ finrank 𝔽₂ W / 2 ^ finrank 𝔽₂ X := by
  rw [pr_unif', card_submodule W, natCard_eq_pow_finrank (K := 𝔽₂) (V := X)]
  simp

/-- A linear map sends a uniform vector to a uniform element of its image. -/
theorem pr_linear_eq_le (φ : X →ₗ[𝔽₂] Y) (y : Y) : (unif X).pr (φ · = y) ≤ 1 / Nat.card (LinearMap.range φ) := by
  by_cases hy : y ∈ LinearMap.range φ
  · have uniform := law_of_surjective φ.rangeRestrict.toAddMonoidHom φ.surjective_rangeRestrict
    rw [← mass_unif' (⟨y, hy⟩ : LinearMap.range φ), Law.mass, ← pr_unif_comp uniform]
    exact Law.pr_mono _ fun x h => Subtype.ext h
  · have never (x) : φ x ≠ y := fun h => hy ⟨x, h⟩
    simp [never]

/-- A random linear map takes independent uniform values at linearly independent vectors. -/
theorem pr_forall_linearMap {ι : Type} [Fintype ι] {v : ι → X} (hv : LinearIndependent 𝔽₂ v) (E : ι → Y → Prop) :
    ((unif (X →ₗ[𝔽₂] Y)).pr fun φ => ∀ i, E i (φ (v i))) = ∏ i, (unif Y).pr (E i) := by
  have uniform := law_of_surjective (AddMonoidHom.mk' (fun (φ : X →ₗ[𝔽₂] Y) i => φ (v i)) fun _ _ => rfl)
    fun w => (hv.exists_linearMap_apply_eq w).imp fun _ => funext
  rw [← Law.pr_pi_forall, ← unif_pi, ← pr_unif_comp uniform]
  rfl

end AndGates
