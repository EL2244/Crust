import Homomorphic.Gate.Errors
import Homomorphic.Gate.Hiding
import Homomorphic.Parameters.Tuning

/-! # For large `n` the parameters meet all the conditions

This is where the logarithms are counted. -/

noncomputable section
namespace Homomorphic.Tuning
open Complexity Cryptography Filter Real

variable (T : Tuning)

/-- What holds for all large dimensions holds for all stages. -/
theorem all_stages {P : Shape → Prop} (h : ∀ᶠ ρ in atTop, ∀ r, P (T.shape r ρ)) : ∀ᶠ r in atTop, ∀ i, P (T.stage r i) :=
  let ⟨r₀, h⟩ := eventually_atTop.1 h
  eventually_atTop.2 ⟨r₀, fun r le _ => h _ (le.trans (Nat.le_add_right _ _)) r⟩

theorem valid : ∀ᶠ r in atTop, ∀ i, (T.stage r i).Valid := T.all_stages <| by
  filter_upwards [paths_succeed T.three_le T.μ_pos T.μ_lt_one, T.rate, T.margin_small, T.margin_large,
    eventually_ge_atTop (5 * T.k)] with ρ paths rate small margin large r
  have := T.three_le
  have := T.one_le_y
  have long : 2 * ρ + 1 + ρ ≤ weightBound T.μ (2 ^ ρ) := by
    have := le_weightBound T.μ_pos ρ
    have := Nat.le_self_pow (n := 7) (by omega) ρ
    omega
  obtain ⟨-, lower, upper, quiet⟩ := rate r
  refine ⟨T.three_le, large.trans Nat.lt_two_pow_self.le, show 0 < weightBound _ _ by omega, by linarith,
    paths.trans (le_trans (le_trans ?_ (one_div_le_one_div_of_le (by positivity) small)) lower)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ ρ) (2 * ρ + 1).lt_two_pow_self.le).trans
    ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right two_pos long))

theorem one_lt_surplus : (1 : ℝ) < 2 ^ (sampleExponent T.k T.μ - 1) :=
  one_lt_rpow one_lt_two (sub_pos.2 (one_lt_sampleExponent T.three_le T.μ_lt_one))

theorem le_rows {N r ρ : ℕ} (h : (N : ℝ) ≤ 2 ^ ρ * (2 ^ (sampleExponent T.k T.μ - 1)) ^ ρ) : N ≤ (T.shape r ρ).m :=
  Nat.le_floor (h.trans_eq (by rw [two_pow_rpow, ← mul_pow, mul_comm, ← rpow_add_one two_ne_zero, sub_add_cancel]))

theorem enoughVotes {σ : ℝ} (lt : σ < 1) :
    ∀ᶠ r in atTop, ∀ i, (T.stage r i).EnoughVotes σ := T.all_stages (P := (·.EnoughVotes σ)) <| by
  have gap : 0 < (1 - σ) / 5 := by linarith
  filter_upwards [eventually_poly_le T.one_lt_surplus 80 1,
    eventually_mul_pow_le two_pos (show 2 < exp 3 by linarith [add_one_le_exp 3]) ((1 - σ) / 5)⁻¹ 0] with ρ many small r
  have rows : 2 * (40 * ρ * 2 ^ ρ) ≤ (T.shape r ρ).m := T.le_rows (by push_cast; nlinarith [pow_pos (two_pos (α := ℝ)) ρ])
  have votes : ρ * (3 : ℝ) ≤ ((T.shape r ρ).m / 2 : ℕ) * (T.k / 2 ^ ρ / 40) := by
    have : 40 * ρ * (2 : ℝ) ^ ρ ≤ ((T.shape r ρ).m / 2 : ℕ) := by exact_mod_cast (by omega : 40 * ρ * 2 ^ ρ ≤ (T.shape r ρ).m / 2)
    have : (3 : ℝ) ≤ T.k := by exact_mod_cast T.three_le
    calc _ = 40 * ρ * (2 : ℝ) ^ ρ * (3 / 2 ^ ρ / 40) := by field_simp
      _ ≤ _ := by gcongr
  rw [Shape.EnoughVotes, show ((T.shape r ρ).n : ℝ) = 2 ^ ρ by simp [shape], exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rw [pow_zero, mul_one, ← exp_nat_mul] at small
  exact (inv_mul_le_iff₀ gap).1 (small.trans (exp_le_exp.2 votes))

/-- **Equation (8.2), the weight.** A light ciphertext has `O(M n ^ μ log⁷ n)` variables. -/
theorem exists_weight : ∃ C > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ ρ, r ≤ ρ → ρ ≤ 3 * r →
    (((T.shape r ρ).M * (T.shape r ρ).ℓ + 1 : ℕ) : ℝ) ≤ C * T.M r * r ^ 7 * T.y ^ ρ := by
  refine ⟨2 ^ 23 * 3 ^ 7, by norm_num, ?_⟩
  filter_upwards [T.M_pos, eventually_ge_atTop 1] with r hM hr ρ low high
  have := T.one_le_y
  have pos : 0 < T.M r * weightBound T.μ (2 ^ ρ) :=
    Nat.mul_pos hM ((Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))).trans_le (le_weightBound T.μ_pos ρ))
  have : (ρ : ℝ) ≤ 3 * r := by exact_mod_cast high
  have : (weightBound T.μ (2 ^ ρ) : ℝ) ≤ 2 ^ 22 * (3 * r) ^ 7 * T.y ^ ρ :=
    (weightBound_le T.μ_pos (by omega)).trans (by rw [← y]; gcongr)
  calc _ ≤ 2 * (T.M r * weightBound T.μ (2 ^ ρ) : ℝ) := by simp only [shape]; norm_cast; omega
    _ ≤ 2 * (T.M r * (2 ^ 22 * (3 * r) ^ 7 * T.y ^ ρ)) := by gcongr
    _ = _ := by ring

/-- **Equation (8.2), the noise.** An entry causes an error with probability `O(M log n / n ^ μ)`, divided by the margin. -/
theorem exists_errorRate : ∃ C > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ ρ, r ≤ ρ → ρ ≤ 3 * r →
    (T.shape r ρ).errorRate ≤ C * T.M r * r / (T.y ^ ρ * T.margin r) := by
  have three := T.three_le
  have := T.one_le_y
  obtain ⟨r₀, rate⟩ := eventually_atTop.1 T.rate
  refine ⟨18 * T.k, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop 1, T.margin_large] with r late hr margin ρ low high
  have paths : (pathLength (2 ^ ρ) * T.k + 2 : ℝ) ≤ 9 * T.k * r := by rw [pathLength_two_pow]; norm_cast; nlinarith
  have noise : (T.shape r ρ).η ≤ 2 * (1 / (T.y ^ ρ * T.margin r)) :=
    (rate ρ (by omega) r).2.2.1.trans (by have := T.margin_mono low; unfold noise; gcongr)
  have := (T.shape r ρ).η_pos
  calc T.M r * (pathLength (2 ^ ρ) * T.k + 2) * (T.shape r ρ).η
      ≤ T.M r * (9 * T.k * r) * (2 * (1 / (T.y ^ ρ * T.margin r))) := by gcongr
    _ = _ := by ring

theorem L_le : ∀ᶠ r : ℕ in atTop, ((T.shape r r).L : ℝ) ≤ 4 * r * ((T.shape r r).M * (T.shape r r).ℓ + 1 : ℕ) := by
  filter_upwards [T.valid, eventually_ge_atTop 1] with r valid hr
  have pos := (T.stage_last r ▸ valid (T.I r)).ℓ_pos
  rw [Shape.L, show Nat.clog 2 (T.shape r r).n = r from Nat.clog_pow 2 r one_lt_two]
  norm_cast
  have := Nat.le_mul_of_pos_right (T.shape r r).M pos
  nlinarith

/-- **Inequality (8.9).** A fresh copy is right nine times in ten. -/
theorem fresh : ∀ᶠ r in atTop, (T.shape r r).L * (T.shape r r).errorRate ≤ 1 / 10 := by
  obtain ⟨A, _, weight⟩ := T.exists_weight
  obtain ⟨B, _, rate⟩ := T.exists_errorRate
  have := T.one_le_y
  filter_upwards [weight, rate, T.L_le, T.margin_large, T.margin_changes (40 * A * B)] with r weight rate length _ margin
  calc _ ≤ 4 * r * (A * T.M r * r ^ 7 * T.y ^ r) * (B * T.M r * r / (T.y ^ r * T.margin r)) :=
        mul_le_mul (length.trans (mul_le_mul_of_nonneg_left (weight r le_rfl (by omega)) (by positivity))) (rate r le_rfl (by omega))
          (Shape.errorRate_nonneg _) (by positivity)
    _ = 4 * A * B * (T.M r ^ 2 * r ^ 9) / T.margin r := by field_simp
    _ ≤ 4 * A * B * (T.M r ^ 3 * r ^ 9) / T.margin r := by
        have : (T.M r : ℝ) ^ 2 ≤ T.M r ^ 3 := by norm_cast; nlinarith [Nat.le_mul_self (T.M r)]
        generalize (T.M r : ℝ) ^ 2 = a at this
        gcongr
    _ ≤ _ := (div_le_iff₀ (by linarith)).2 (by linarith)

/-- **Equation (8.5) and inequality (8.10).** A copy of `W`, which has `O(R)` gates, is right nine times in ten. -/
theorem errs (c : ℕ) : ∀ᶠ r in atTop, ∃ δ, (sparseGate (T.stage r) (T.I r)).Errs δ ∧ ∀ w ≤ c * (T.M r + 1), w * δ ≤ 1 / 10 := by
  obtain ⟨A, _, weight⟩ := T.exists_weight
  obtain ⟨B, _, rate⟩ := T.exists_errorRate
  have := T.one_le_y
  filter_upwards [weight, rate, T.valid, T.fresh, T.few_stages, T.M_pos, T.margin_large, T.margin_changes (80 * c * A * B * T.y),
    T.margin_products (40 * c * A ^ 2 * B)] with r weight rate valid fresh few hM _ changes products
  have : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  -- After the key is halved, a ciphertext is too heavy only by the constant factor `y`.
  have change (i) (lt : i < T.I r) : ((T.stage r i).M * (T.stage r i).ℓ + 1 : ℕ) * (T.stage r (i + 1)).errorRate ≤
      A * B * T.y * T.M r ^ 2 * r ^ 8 / T.margin r := by
    refine (mul_le_mul (weight _ (by omega) (by omega)) (rate _ (by omega) (by omega)) (Shape.errorRate_nonneg _)
      (by positivity)).trans_eq ?_
    rw [show r + (T.I r - i) = r + (T.I r - (i + 1)) + 1 by omega, pow_succ T.y]
    field_simp
  -- Under the longest key, the weight of a product is normal.
  have product : (((T.stage r (T.I r)).M * (T.stage r (T.I r)).ℓ + 1) ^ 2 : ℕ) * (T.stage r 0).errorRate ≤
      A ^ 2 * B * T.M r ^ 3 * r ^ 6 / T.margin r := by
    have top : (T.stage r 0).errorRate ≤ B * T.M r * r / ((T.y ^ r) ^ 2 * r ^ 9 * T.margin r) :=
      (rate (r + T.I r) (by omega) (by omega)).trans (by have := T.top_large r; gcongr)
    rw [stage_last, Nat.cast_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (weight r le_rfl (by omega)) 2) top (Shape.errorRate_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  refine ⟨_, sparseGate_errs (fun i _ => valid i) (by positivity) change (by rwa [stage_last]), fun w small => ?_⟩
  have gates : (w : ℝ) ≤ 2 * c * T.M r := by norm_cast; nlinarith only [small, hM]
  have stages : (T.I r : ℝ) ≤ 2 * r := by norm_cast; omega
  have := (T.stage r 0).errorRate_nonneg
  calc _ ≤ 2 * c * T.M r * (2 * r * (A * B * T.y * T.M r ^ 2 * r ^ 8 / T.margin r) + A ^ 2 * B * T.M r ^ 3 * r ^ 6 / T.margin r) := by
        gcongr
    _ = (80 * c * A * B * T.y * (T.M r ^ 3 * r ^ 9) + 40 * c * A ^ 2 * B * (T.M r ^ 4 * r ^ 6)) / 20 / T.margin r := by ring
    _ ≤ _ := (div_le_iff₀ (by linarith)).2 (by linarith only [changes, products])

/-- **Condition (8.7).** -/
theorem shortMessages : ∀ᶠ r in atTop, ShortMessages (T.stage r) (T.I r) := by
  obtain ⟨A, _, weight⟩ := T.exists_weight
  filter_upwards [T.M_small, T.M_pos, T.L_le, weight, eventually_mul_pow_le (one_pos.trans_le T.one_le_y) T.y_lt_two (2 * A) 8]
    with r small hM length weight light
  have surplus := T.one_lt_surplus.le
  have linear {ρ} (le : r ≤ ρ) : 2 ^ ρ * (4 * T.M r) ≤ (T.shape r ρ).m :=
    T.le_rows (by push_cast; exact mul_le_mul_of_nonneg_left (small.trans (pow_le_pow_right₀ surplus le)) (by positivity))
  refine ⟨?_, fun i lt => le_of_eq_of_le ?_ (linear (Nat.le_add_right _ _)), ?_⟩
  · have square : (2 ^ r * (4 * T.M r)) ^ 2 ≤ (T.shape r (r + T.I r)).m := T.le_rows <|
      calc _ ≤ (2 ^ r * ((2 : ℝ) ^ (sampleExponent T.k T.μ - 1)) ^ r) ^ 2 := by push_cast; gcongr
        _ ≤ _ := by rw [← mul_pow, ← mul_pow, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by unfold I; omega)
    have := Nat.mul_pos hM (Nat.two_pow_pos r)
    rw [stage_last]
    exact le_trans (by simp only [shape]; nlinarith only [this]) square
  · simp only [stage, shape, show r + (T.I r - i) = r + (T.I r - (i + 1)) + 1 by omega]
    ring
  · rw [stage_last]
    refine le_trans (Nat.cast_le.1 (?_ : (_ : ℝ) ≤ _)) (linear le_rfl)
    have := length.trans (mul_le_mul_of_nonneg_left (weight r le_rfl (by omega)) (by positivity))
    push_cast
    linarith only [this, mul_le_mul_of_nonneg_left light (T.M r).cast_nonneg]

end Homomorphic.Tuning
