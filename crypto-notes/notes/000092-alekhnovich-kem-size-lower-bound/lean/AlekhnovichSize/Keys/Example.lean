import AlekhnovichSize.Keys

/-!
# The hypotheses of Theorem 4.2 can be met

If decoding `t` errors at length `2t²` has `Ω(t)` bits of security, then the usual scheme has `λ` bits of security at length
`O(λ²)`. So the theorem speaks of real schemes, and its bound is right up to the logarithm.
-/

noncomputable section
namespace AlekhnovichSize.UsualKey
open Complexity Cryptography Filter Real

private theorem eventually_hides : ∀ᶠ x : ℕ in atTop, ∀ k t : ℕ, 0 < k → 40 * t ≤ k → (2 * k) ^ 5 ≤ x →
    exp (-(t / 4)) ≤ 1 / (x : ℝ) ^ 48 → (x : ℝ) ^ 48 ≤ 2 ^ k →
    Unpredictable (SD (2 * k) k t) (x ^ 48) (1 / (x : ℝ) ^ 48) → (usualScheme k t).Hides x (1 / x) := by
  have sizes : ∀ᶠ x : ℕ in atTop, 2 * x ≤ x ^ 2 ∧ 10 * (x + x) ≤ x ^ 2 ∧ 200 * ((2 * x) ^ 5 + (x ^ 2) ^ 23) ≤ x ^ 48 ∧
      5 * ((2 * x) ^ 5 + glSize (2 * x) (x ^ 2) (x ^ 2)) ≤ x ^ 48 := by growth
  have errors : ∀ᶠ x : ℕ in atTop, 4 * (1 / (x : ℝ) ^ 48) + 1 / (x : ℝ) ^ 48 ≤ 1 / ((x ^ 2 : ℕ) : ℝ) ^ 23 ∧
      2 * glError (2 * x) (x ^ 2) ((2 * x + 1) * (1 / (x : ℝ) ^ 48) + 2 * (1 / (x : ℝ) ^ 48)) + 2 * (1 / (x ^ 2 : ℕ)) ≤ 1 / x := by
    growth
  filter_upwards [sizes, errors] with x ⟨length, size, keySize, maskSize⟩ ⟨keyError, total⟩ k t k0 sparse power tail long hard
    guess small
  have short : k ≤ x := by have := Nat.le_self_pow (n := 5) (by omega) (2 * k); omega
  have x0 : (0 : ℝ) < x := by exact_mod_cast k0.trans_le short
  have rate : (usualScheme k t).p = t / k :=
    min_eq_left ((div_le_div_iff₀ (by positivity) (by norm_num)).2 (by exact_mod_cast (by omega : t * 40 ≤ 1 * k)))
  have key := NoisyEquations.SearchHard.decision (N := x ^ 2)
    (Unpredictable.mono (key_hard (hard.mono (le_trans (by gcongr) keySize) le_rfl)) le_rfl (le_trans (by gcongr) keyError))
    (by omega) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  have error := error_hard (T := glSize (Fintype.card (Fin (2 * k))) (x ^ 2) (x ^ 2))
    (hard.mono (le_trans (by rw [Fintype.card_fin]; unfold glSize; gcongr) maskSize) le_rfl) k0 (by omega)
  have mask := error.innerProduct (by omega)
  rw [← rate, Fintype.card_fin] at mask
  refine (hides_of_pseudorandom key mask k0 (le_trans (by gcongr) size) guess small).trans (le_trans ?_ total)
  unfold glError
  gcongr

private theorem eventually_secure : ∀ᶠ lam : ℕ in atTop, ∀ k t, 200 * lam ≤ t → 40 * t ≤ k → k ≤ lam ^ 3 →
    Unpredictable (SD (2 * k) k t) ((2 ^ lam) ^ 48) (1 / (2 ^ lam) ^ 48) → BitSecure lam (usualScheme k t).Hides := by
  filter_upwards [eventually_gt_atTop 0, (show Tendsto (2 ^ · : ℕ → ℕ) atTop atTop by growth).eventually eventually_hides,
    show ∀ᶠ lam : ℕ in atTop, (2 * lam ^ 3) ^ 5 ≤ 2 ^ lam by growth] with lam pos hides power k t heavy sparse short hard
  push_cast at hides
  have tail : exp (-(t / 4)) ≤ 1 / (2 ^ lam) ^ 48 := by
    rw [← le_log_iff_exp_le (by positivity), one_div, log_inv, log_pow, log_pow, Nat.cast_ofNat]
    linarith [show (200 * lam : ℝ) ≤ t by exact_mod_cast heavy, mul_le_mul_of_nonneg_left log_two_lt_one.le lam.cast_nonneg,
      lam.cast_nonneg (α := ℝ)]
  have := hides k t (by omega) sparse (le_trans (by gcongr) power) tail
    (pow_mul (2 : ℝ) .. ▸ pow_le_pow_right₀ one_le_two (by omega)) hard
  simpa [logb_two_two_pow] using OneBitScheme.Hides.bitSecure (S := 2 ^ lam) (by simpa using this) (Nat.two_pow_pos lam)

theorem quadratic_length_suffices {δ : ℝ} (δ0 : 0 < δ)
    (hard : ∀ᶠ t : ℕ in atTop, BitSecure (δ * t) (Unpredictable (SD (2 * t ^ 2) (t ^ 2) t))) :
    ∃ D : ℕ, ∀ᶠ lam : ℕ in atTop,
      letI E := usualScheme ((D * lam) ^ 2) (D * lam)
      E.IsEfficient lam 11 ∧ BitSecure lam E.Hides := by
  obtain ⟨D, large, enough⟩ := ((eventually_ge_atTop 200).and (show ∀ᶠ D : ℕ in atTop, 96 ≤ δ * D by growth)).exists
  have grows (lam : ℕ) : lam ≤ D * lam := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨D, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_secure, (tendsto_atTop_mono grows tendsto_id).eventually hard,
    show ∀ᶠ lam : ℕ in atTop, (D * lam) ^ 2 ≤ lam ^ 3 ∧ 3 * (2 * (D * lam) ^ 2) ^ 5 ≤ lam ^ 11 by growth,
    show ∀ᶠ lam : ℕ in atTop, 1 ≤ 11 * logb 2 lam ∧ 1 / (lam : ℝ) ^ 11 ≤ exp (-4) by growth]
    with lam two secure hard ⟨short, size⟩ ⟨lg, noticeable⟩
  have many : 200 * 2 ≤ D * lam := Nat.mul_le_mul large two
  have sparse : 40 * (D * lam) ≤ (D * lam) ^ 2 := sq (D * lam) ▸ Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨by simpa [usualScheme] using lg, hasSize (by omega) size, noticeable.trans ?_⟩,
    secure _ _ (Nat.mul_le_mul_right _ large) sparse short ((hard ((2 ^ lam) ^ 48) (Nat.pow_pos (Nat.two_pow_pos _))).mono le_rfl ?_)⟩
  · generalize D * lam = t at *
    have many' : (400 : ℝ) ≤ t := by exact_mod_cast many
    have small : (1 / t : ℝ) ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have rate : (usualScheme (t ^ 2) t).p = 1 / t :=
      (congrArg (min · (1 / 40 : ℝ)) (by push_cast; field_simp)).trans (min_eq_left small)
    rw [correlation_eq (by omega), rate]
    exact le_trans (le_of_eq (by congr 1; field_simp; norm_num))
      (exp_neg_two_mul_le_one_sub_pow (x := 2 * (1 / t)) (by positivity) (by linarith) t)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
      ← pow_mul, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [mul_le_mul_of_nonneg_right enough lam.cast_nonneg])

end AlekhnovichSize.UsualKey
