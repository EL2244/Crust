import CollisionMemory.Reaction
import CollisionMemory.Planting
import CollisionMemory.LargeDomains
import CollisionMemory.Loss

/-! # Finding a collision, and noticing one (Theorem 3.3, and Corollary 3.4(i) and (ii)) -/

noncomputable section
namespace CollisionMemory
open Finset Function Filter Shared.Quantum

/-- **Theorem 3.3(a).** -/
theorem collision_bound : CollisionBound := by
  intro M N T S h ℓ _ p A fits
  refine (Law.ex_comm (unif (Fin M → Fin N)) A fun f (P : Program _ _ _) => P.prob f (IsCollision f)).trans_le
    (Law.ex_le_const_support _ fun P hP => ?_)
  obtain ⟨E, _, G, out, state, prob⟩ := P.exists_queryState
  have final : FinalState T S G := ⟨_, fun lt => fits.2 lt P hP, state.mono (fits.1 P hP) le_rfl⟩
  simpa only [prob, Fintype.card_fin] using final.collision_le p (Fintype.card_fin M).le (Fintype.card_fin N).le out

/-- The advantage against a planted collision is its effect, averaged over the pairs of positions. -/
theorem plantedEffect_eq_mul {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (a : (X → Y) → ℝ) : plantedEffect a =
      Fintype.card X * (Fintype.card X - 1) * ((plantedCollision X Y).ex a - (unif (X → Y)).ex a) := by
  have mean (φ : X → X → ℝ) : sumPairs φ = Fintype.card (X × X) * ((unif (X × X)).pr (fun p => p.1 ≠ p.2) *
      ((unif (X × X)).cond fun p => p.1 ≠ p.2).ex fun p => φ p.1 p.2) := by
    rw [Law.pr_mul_ex_cond, ← sum_eq_card_mul_ex_unif, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by rw [← filter_ne, sum_filter]
  rw [← sumPairs_const, plantedEffect_eq_sumPairs, mean, mean, Law.ex_const]
  simp only [copyEffect, Law.ex_sub, Law.ex_const]
  rfl

/-- **Theorem 3.3(b).** -/
theorem planted_bound : PlantedBound := by
  intro M N T S h ℓ _ _ p A fits
  have small := fits.accepts.abs_plantedEffect_le p (Fintype.card_fin M).le (Fintype.card_fin N).le
  have M2 : (2 : ℝ) ≤ M := by exact_mod_cast p.two_le_M
  have pairs : (M : ℝ) ^ 2 / 2 ≤ |M * (M - 1 : ℝ)| :=
    le_trans (by linarith [mul_le_mul_of_nonneg_left M2 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (le_abs_self _)
  rw [plantedEffect_eq_mul, abs_mul, Υ_sq, Fintype.card_fin] at small
  have := (mul_le_mul_of_nonneg_right pairs (abs_nonneg _)).trans small
  rw [advantage, le_div_iff₀ (pow_pos (by linarith) 2)]
  linarith [W_nonneg T S h ℓ]

/-- Hash the positions down to `N²`, and apply Theorem 3.3(a). Space beyond `T` does not count. -/
theorem collision_tradeoff_min {p : ℝ} (hp : 0 < p) : Tradeoff 1 fun N _ T S =>
    ∃ (M S' : ℕ) (A : Algorithm (Fin M) (Fin N) (Fin M × Fin M)), A.Within T S' ∧ min S' T = min S T ∧ p ≤ collisionProb A := by
  rw [← Nat.cast_one (R := ℝ)]
  refine tradeoff_of_bound 1 2 one_lt_two (2 / p) 0 ?_
  have large (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ √(n : ℝ) := by growth
  filter_upwards [large (3456 / p), large 1, eventually_ge_atTop 2] with N root one N2
  rintro _ T S h ℓ fast parameters ⟨M, S', A, within, same, success⟩
  have bound := large_domains N T S' _ N2 (fun B within => collision_bound _ N T _ h ℓ
    (parameters.shrink parameters.two_le_M le_rfl N2 (Nat.le_self_pow two_ne_zero N)) B (same ▸ within.fits)) M A within
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have few : (T : ℝ) ≤ √N := Real.le_sqrt_of_sq_le (by rw [pow_one] at fast; exact_mod_cast fast)
  have error : 27 * (2 * T + 2 : ℝ) ^ 3 / N ^ 2 ≤ p / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc 27 * (2 * T + 2 : ℝ) ^ 3 ≤ 27 * (4 * √N) ^ 3 := by gcongr; linarith
      _ ≤ p / 2 * (√N ^ 2) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).1 root) (pow_nonneg (Real.sqrt_nonneg N) 3)]
      _ = _ := by rw [Real.sq_sqrt N0.le]
  have := (le_div_iff₀ N0).1 (show p / 2 ≤ W T (min S T) h ℓ / N by linarith)
  rw [pow_one, pow_zero, mul_one, div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

/-- **Finding a collision needs `T²S ≥ N ^ (1 - o(1))`.** -/
theorem collision_tradeoff : CollisionTradeoff := fun _ hp ε hε =>
  (collision_tradeoff_min hp ε hε).mono fun _ bound _ T T1 S S1 ⟨M, A, within, success⟩ =>
    bound T T1 S S1 ⟨M, S, A, within, rfl, success⟩

/-- **With little memory there is no quantum speed-up.** -/
theorem no_speedup_without_memory : NoSpeedupWithoutMemory := by
  intro p hp ε hε
  have positive : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by growth
  filter_upwards [collision_tradeoff p hp ε hε, collision_tradeoff_min hp (1 / 2) (by norm_num), positive]
    with N tradeoff half positive
  intro _ M T S A within success small
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have padded : A.Within (max T 1) (max S 1) := ⟨fun P hP => (within.1 P hP).trans (le_max_left _ _),
    fun P hP => (within.2 P hP).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _))⟩
  rcases T.eq_zero_or_pos with rfl | T1
  · have := half 1 le_rfl 1 le_rfl ⟨M, _, A, padded, by omega, success⟩
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Nat.cast_one] at this
    linarith
  rw [max_eq_left (show 1 ≤ T from T1)] at padded
  have space : ((max S 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le small (Real.one_le_rpow N1 hε.le)
  have N0 : (0 : ℝ) < N := by linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg T) (le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos N0 ε))
  calc ((N : ℝ) ^ (1 / 2 - ε)) ^ 2 * (N : ℝ) ^ ε = (N : ℝ) ^ (1 - ε) := by
        rw [sq, ← Real.rpow_add N0, ← Real.rpow_add N0]; congr 1; ring
    _ ≤ _ := tradeoff T T1 _ (le_max_right S 1) ⟨M, A, padded, success⟩
    _ ≤ _ := mul_le_mul_of_nonneg_left space (by positivity)

end CollisionMemory
