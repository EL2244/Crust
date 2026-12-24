import ShamirLeakage.AboveOneHalf.Terms

/-!
# Thresholds above one half (Proposition 10.2)

This is the paper's warm-up. It uses only Fourier analysis and list recovery, and nothing else depends on it. The
advantage is at most a sum over the linear relations, and that sum is little more than polynomially many terms of size
about `c_m ^ t`.
-/

namespace ShamirLeakage

open Filter Finset Real

/-- An error `O(1 / p)` in the base costs only a constant factor, because `t ≤ p`. -/
theorem AboveOneHalf.add_div_pow_le {c A : ℝ} {t p : ℕ} (hc : 1 / 2 ≤ c) (hA : 0 ≤ A) (le : t ≤ p) :
    (c + A / p) ^ t ≤ exp (2 * A) * c ^ t := by
  have small : 0 ≤ A / p := by positivity
  have pos : 0 < c := by linarith
  calc (c + A / p) ^ t ≤ (exp (2 * (A / p)) * c) ^ t :=
        pow_le_pow_left₀ (by linarith) (by nlinarith [add_one_le_exp (2 * (A / p))]) t
    _ = exp (2 * A * (t / p)) * c ^ t := by rw [mul_pow, ← exp_nat_mul]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.2 <| mul_le_of_le_one_right (by positivity) <|
        div_le_one_of_le₀ (Nat.cast_le.2 le) p.cast_nonneg) (by positivity)

/-- **Proposition 10.2.** -/
theorem above_one_half : AboveOneHalf := by
  intro α m hα hm
  obtain ⟨N, hN⟩ := exists_nat_gt (α - 1 / 2)⁻¹
  obtain ⟨D, terms⟩ := AboveOneHalf.sum_terms_le (M := 2 ^ m) (one_le_pow₀ one_le_two) (Nat.le_add_left 8 N)
  obtain ⟨K, hK⟩ := exists_nat_gt (exp (2 * (2 ^ m * (2 * π))))
  refine ⟨D + 1, ?_⟩
  filter_upwards [terms, eventually_ge_atTop (2 * (N + 8)), eventually_ge_atTop (K + 1)]
  intro n terms large₁ large₂ t lower upper p _ z hz L s s'
  have half : n + 2 * (n / (N + 8)) ≤ 2 * t := by
    have part : ((N + 8) * (n / (N + 8) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n (N + 8)
    generalize n / (N + 8) = r at part ⊢
    suffices (n + 2 * r : ℝ) ≤ 2 * t by exact_mod_cast this
    have gap : 1 ≤ (α - 1 / 2) * (N + 8) := (inv_mul_le_iff₀ (sub_pos.2 hα)).1 (by linarith)
    linarith [mul_le_mul_of_nonneg_left part (sub_pos.2 hα).le, mul_le_mul_of_nonneg_right gap r.cast_nonneg]
  have two : 2 ≤ n / (N + 8) := (Nat.le_div_iff_mul_le (by omega)).2 large₁
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  -- Name each party by its point.
  obtain ⟨L, rfl⟩ : ∃ L' : ZMod p → ZMod p → Fin m → Bool, (fun i => L' (z i)) = L :=
    ⟨Function.extend z L default, funext (hz.1.extend_apply _ _)⟩
  have hp := Resilience.lt_of_validPoints hz
  have arc := Resilience.half_le_arcFactor hm
  have nonneg : 0 ≤ arcFactor m ^ (k + 1) := pow_nonneg (by linarith) _
  calc _ ≤ n ^ D * (arcFactor m + 2 ^ m * (2 * π / p)) ^ (k + 1) + 2⁻¹ ^ n :=
        (AboveOneHalf.advantage_le_sum hz.1 k L s s').trans <| terms p _ k (by simp [card_image_of_injective _ hz.1]) hp
          (by simpa using hz.2) (by omega) (by omega) _ _ fun y => AboveOneHalf.isWeight (L y)
    _ ≤ n ^ D * (K * arcFactor m ^ (k + 1)) + n ^ D * arcFactor m ^ (k + 1) := by
        rw [← mul_div_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
        · exact (AboveOneHalf.add_div_pow_le arc (by positivity) (upper.trans hp.le)).trans
            (mul_le_mul_of_nonneg_right hK.le nonneg)
        · exact ((pow_le_pow_of_le_one (by norm_num) (by norm_num) upper).trans
            (pow_le_pow_left₀ (by norm_num) (by linarith) _)).trans
            (le_mul_of_one_le_left nonneg (one_le_pow₀ (Nat.one_le_cast.2 (by omega))))
    _ = n ^ D * (K + 1 : ℕ) * arcFactor m ^ (k + 1) := by push_cast; ring
    _ ≤ _ := by rw [pow_succ (n : ℝ)]; gcongr

end ShamirLeakage
