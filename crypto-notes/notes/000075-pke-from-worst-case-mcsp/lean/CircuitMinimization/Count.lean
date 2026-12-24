import CircuitMinimization.Count.Estimates
import CircuitMinimization.Hints
import CircuitMinimization.Lookups
import CircuitMinimization.Scheme
import CircuitMinimization.Statements

/-! # Encryption from the hardness of learning

An attack on the scheme gives a learner. That is of use only because the scheme is cheaper than learning: its cost is governed by the
number 2^g of products, and g is about s/√(log s). -/

noncomputable section
namespace CircuitMinimization
open Pke Filter

/-- If circuits with s gates are hard to learn, then the two conditions of the scheme hold at every scale z a little above s/√(log s). -/
theorem two_conditions_of_hardness : ∃ C, ∀ (c : ℕ) {θ : ℝ}, θ < 1 / 2 → ∀ᶠ s : ℕ in atTop, ∀ {n K z L : ℕ}, n ≤ s ^ c →
    4 * log₂ s ^ 2 ≤ K → s ≤ z * log₂ s ^ θ → z ≤ L → L ≤ s → ¬HasLearner n s (2 ^ (C * L)) → TwoConditions K z L := by
  obtain ⟨C₁, labels⟩ := pseudorandom_labels
  obtain ⟨C₂, hints⟩ := hints_are_hard
  refine ⟨3 * C₁ + C₂, fun c θ lt => ?_⟩
  have scale := lowExp_floor_rpow (β := 9 / 10) (by norm_num)
  filter_upwards [exists_universal_formula (c := c + 1) (by omega), hints c, width_is_small lt (C₂ + 2),
    near_linear (80 * (c + 1 : ℕ)), log₂_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 1,
    (by growth : ∀ᶠ s : ℕ in atTop, 2 ≤ ⌊(s : ℝ) ^ (9 / 10 : ℝ)⌋₊),
    (by growth : ∀ᶠ s : ℕ in atTop, C₁ * (3 * s) ≤ 2 ^ (⌊(s : ℝ) ^ (9 / 10 : ℝ)⌋₊ / 2))]
    with s identity hints narrow ⟨few_lookups, short, long⟩ one s_pos two few_circuits n K z L inputs factors wide z_le L_le hard
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  replace long := long z (wide.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le one (by linarith)).trans (Real.rpow_one _).le) z.cast_nonneg))
  have room : C₂ * width s + 2 * width s ≤ z := by
    rw [← add_mul]
    exact_mod_cast le_of_mul_le_mul_right (narrow.trans wide) (Real.rpow_pos_of_pos (by linarith) θ)
  -- Every small circuit is a short sum of products of lookups.
  obtain ⟨v, ν, F, length, universal⟩ := identity n (inputs.trans (Nat.pow_le_pow_right s_pos c.le_succ))
  constructor
  · -- So the pseudorandom labels are a lookup generator.
    obtain ⟨J, J_le, ⟨labels⟩⟩ := labels (n := n) (s := s) (L := 3 * L) (by omega)
      fun easy => hard (easy.mono le_rfl (pow (by nlinarith only [Nat.zero_le (C₂ * L)])))
    have K_le : lookups s ≤ K := Nat.cast_le.1 ((lookups_le one).trans factors)
    have K_pos : 0 < lookups s := Nat.pow_pos (by decide)
    have products : J * 2 ^ width s ≤ 2 ^ z :=
      (mul_le_pow_add (J_le.trans ((Nat.mul_le_mul_left _ (by omega)).trans few_circuits)) le_rfl).trans (pow (by omega))
    exact (labels.lookup_generator (A := L) (L := L) universal K_pos (by omega) products (by omega) (by omega)).mono
      (by omega) le_rfl K_le le_rfl le_rfl
  · -- And circular security comes for free.
    exact hints universal inputs (short v length) (Nat.cast_le.1 ((lookups_le one).trans few_lookups)) long (by omega) z_le L_le
      fun easy => hard (easy.mono le_rfl (pow (Nat.mul_le_mul_right _ (by omega))))

/-- **Theorem 12.2.** -/
theorem encryption_from_learning : EncryptionFromLearning := by
  intro γ ε γ_pos γ_lt ε_lt
  have η_pos : 0 < (ε - γ) / 5 := by linarith
  obtain ⟨r, root⟩ := exists_nat_gt (1 / ((ε - γ) / 5))
  obtain ⟨E, secure⟩ := the_scheme (r := r) (Nat.cast_pos.1 ((one_div_pos.2 η_pos).trans root))
  obtain ⟨C, conditions⟩ := two_conditions_of_hardness
  refine ⟨E, fun c => ?_⟩
  obtain ⟨s₀, conditions⟩ := eventually_atTop.1 (conditions c (θ := 1 / 2 - (ε - γ) / 5) (by linarith))
  filter_upwards [secure, tendsto_log2.eventually_ge_atTop (s₀ + 2),
    tendsto_log2.eventually (the_count (ε := ε) γ_pos η_pos (by linarith) ε_lt ((div_le_iff₀' η_pos).1 root.le) C)]
    with t secure large ⟨w, β, overhead, β_le, enough, count⟩ n s
  rw [mul_div_assoc, ← Nat.log2_eq_log_two]
  intro ℓ σ lower upper inputs hard
  obtain ⟨s_large, factors, scales, L_le, level⟩ := count s lower upper
  refine secure_of_bits (secure w β _ overhead β_le le_rfl fun z scale z_le => ?_) γ_pos.le (by linarith) (by omega) enough
  exact conditions s (by omega) inputs factors (scales z scale) z_le L_le
    fun easy => hard (easy.mono le_rfl (Nat.pow_le_pow_right two_pos level)).learnable

end CircuitMinimization
