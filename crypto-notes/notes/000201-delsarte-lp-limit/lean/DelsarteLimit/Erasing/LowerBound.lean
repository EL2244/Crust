import DelsarteLimit.Erasing.Uncertainty
import DelsarteLimit.Curve.Shape

/-! # Feasible sequences that approach the curve (Proposition 9.1)

The low weights can be erased unless some polynomial is concentrated on them (`Duality`). Below the curve, the sheet
leaves no room for such a polynomial (`Uncertainty`). -/

open Set Filter Real

namespace DelsarteLimit

variable {δ R : ℝ}

/-- Below the curve, every polynomial has an exponentially small fraction of its mass on the low weights. -/
theorem unconcentrated (hδ : δ ∈ Ioo 0 (1 / 2)) (hR : R ∈ Ioo 0 (curve δ)) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, Unconcentrated N ((2 : ℝ) ^ (R * N)) (δ * N) (exp (-κ * N)) := by
  obtain ⟨δ', hδ', rfl⟩ := exists_curve_eq ⟨hR.1, hR.2.trans (curve_mem hδ).2⟩
  have lt : δ < δ' := lt_of_not_ge fun le => hR.2.not_ge (curve_strictAntiOn.antitoneOn hδ' hδ le)
  rcases exists_modulus hδ' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> obtain ⟨V⟩ := nonempty_dualSheet hk
  · exact curve_alpha hk ▸ V.unconcentrated_inner lt
  · exact curve_beta hk ▸ V.unconcentrated_outer lt

/-- **Proposition 9.1.** -/
theorem erasure : Erasure := by
  intro δ hδ R hR
  obtain ⟨κ, hκ, spread⟩ := unconcentrated hδ hR
  obtain ⟨c, hc, lt⟩ := exists_between (lt_min hκ (mul_pos (log_pos one_lt_two) hR.1))
  have faster {a : ℝ} (h : c < a) : ∀ᶠ N : ℕ in atTop, 4 * exp (-a * N) ≤ exp (-c * N) := by
    filter_upwards [eventually_poly_le_exp 4 0 (sub_pos.2 h)] with N large
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub, ← sub_mul, neg_sub_neg]
    simpa using large
  rw [lt_min_iff] at lt
  refine ⟨c, hc, ?_⟩
  filter_upwards [spread, faster lt.1, faster lt.2, eventually_gt_atTop 0] with N spread small small' hN
  refine spread.erase (rpow_pos_of_pos two_pos _) (mul_pos hδ.1 (Nat.cast_pos.2 hN)) (exp_pos _).le ⟨?_, ?_⟩
  · rw [neg_mul, exp_neg, mul_assoc, ← rpow_def_of_pos two_pos] at small'
    rw [div_eq_mul_inv]
    linarith
  · exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) N.cast_nonneg)

/-- Every rate below the curve is feasible. This is one half of Theorem 1.1. -/
theorem le_LP (hδ : δ ∈ Ioo 0 (1 / 2)) (hR : R < curve δ) : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (R * N) ≤ LP N δ := by
  obtain ⟨R', above, below⟩ := exists_between (max_lt hR (curve_mem hδ).1)
  rw [max_lt_iff] at above
  obtain ⟨c, -, erased⟩ := erasure δ hδ R' ⟨above.2, below⟩
  filter_upwards [erased] with N ⟨A, feasible, distance, total, _⟩
  calc (2 : ℝ) ^ (R * N) ≤ 2 ^ (R' * N) :=
        rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right above.1.le N.cast_nonneg)
    _ = size N A := total.symm
    _ ≤ LP N δ := feasible.size_le_LP distance

end DelsarteLimit
