import ThreeQueryLCC.FixedVectors.Rounds

/-!
# The theorem on fixed vectors (Theorem 7.2)

This is all that the bound for nonlinear codes uses about quadratic families. The argument is in `Rounds`, and it
remains only to choose the number `B` there as a power of `2 s Λ / γ`.
-/

namespace ThreeQueryLCC

open Matrix Real
open Fintype (card)

/-- **Theorem 7.2.** A quadratic family cannot have many well-separated fixed vectors. -/
theorem few_fixed_vectors : ∃ K : ℕ,
    ∀ {X m : Type} [Fintype X] [Fintype m] [DecidableEq m] [Nonempty m] {R : X → Matrix m m ℝ} {f : X → m → ℝ} {s : ℕ}
      {Λ γ L : ℝ}, 1 ≤ s → 1 ≤ Λ → 0 < γ → γ ≤ 1 → IsQuadratic R L 1 →
      (∀ x, (R x).frobeniusNorm ^ 2 ≤ s) → (∀ x, ∀ j ≤ 44 * s, (R x ^ j).opNorm ≤ Λ) →
      (∀ x, R x *ᵥ f x = f x) → (∀ x, l2Norm (f x) ≤ 1) → (∀ x y, x ≠ y → γ ≤ l2Norm (f x - f y)) →
      log (card X) ≤ (2 * s * Λ / γ) ^ K * (log (2 * card m) * (log (2 * card m) + L)) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt FixedVectors.directionConstant one_lt_two
  refine ⟨(k + 64) * 45, ?_⟩
  intro X m _ _ _ _ R f s Λ γ L one_le_s one_le_Λ γ_pos γ_le_one quadratic squares powers fixed short separated
  have two_le : 2 ≤ 2 * s * Λ / γ := (le_div_iff₀ γ_pos).2 <| by
    linarith [one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 one_le_s) one_le_Λ]
  have constant_le : FixedVectors.directionConstant ≤ (2 * s * Λ / γ) ^ (k + 64) :=
    hk.le.trans ((pow_le_pow_left₀ zero_le_two two_le k).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have poly_le := calc (32 * (44 * s * Λ) ^ 2 / γ) ^ 4
    _ = (15488 * γ * (2 * s * Λ / γ) ^ 2) ^ 4 := by congr 1; field_simp; norm_num
    _ ≤ ((2 * s * Λ / γ) ^ 14 * (2 * s * Λ / γ) ^ 2) ^ 4 := by
        gcongr
        exact le_trans (by linarith) (pow_le_pow_left₀ zero_le_two two_le 14)
    _ ≤ (2 * s * Λ / γ) ^ (k + 64) := by
        rw [← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ (by linarith) (by omega)
  rw [pow_mul]
  exact FixedVectors.Setting.log_card_le
    { R, f, s, Λ, γ, L, B := _, one_le_s, one_le_Λ, γ_pos, γ_le_one, quadratic, squares, powers, fixed, short,
      separated, constant_le, poly_le }

end ThreeQueryLCC
