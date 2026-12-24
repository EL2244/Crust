import RandomLinearCodes.LowerBounds.Singleton
import RandomLinearCodes.LowerBounds.Volume
import Shared.LinearAlgebra.Numerical

/-!
# No code does much better

The generalized Singleton bound limits the list size, and the volume argument limits the alphabet.
-/

open Filter Real

namespace RandomLinearCodes

theorem lists_must_be_long : ListsMustBeLong := by
  intro R ε hR hε _
  -- Only finitely many list sizes have to be excluded.
  filter_upwards [(eventually_all_finset (.range ⌈(1 - R - ε) / ε⌉₊)).2 fun L _ => eventually_radius_le hR (1 - R - ε) L]
    with n singleton q L code
  by_contra! short
  have := singleton L (Finset.mem_range.2 (Nat.lt_ceil.2 short)) q code
  rw [lt_div_iff₀ hε] at short
  linarith

theorem symbols_must_be_long : SymbolsMustBeLong := by
  intro R ε hR hε gap
  obtain ⟨c, pos, volume⟩ := largeAlphabet_of_short_lists hR hε rfl (by linarith)
  refine ⟨c, pos, volume.mono fun n volume q L code short => ?_⟩
  have ρ_pos := add_pos hR hε
  have : 1 - R - ε ≤ logb 2 (1 / (R + ε)) := by
    refine le_trans ?_ (log_le_logb_two ((one_le_div ρ_pos).2 (by linarith)))
    rw [one_div, log_inv]
    linarith [log_le_sub_one_of_pos ρ_pos]
  rw [div_le_iff₀' hε]
  exact (mul_le_mul (by linarith) this (by linarith) ρ_pos.le).trans (le_of_max_le_left (volume q L (sub_sub 1 R ε ▸ code) short).2)

theorem volume_bound : VolumeBound := by
  intro q R ε ρ L hR hε hρ h1 subexponential codes
  obtain ⟨c, pos, volume⟩ := largeAlphabet_of_short_lists hR hε hρ h1
  obtain ⟨n, code, volume, short⟩ := (codes.and_eventually (volume.and (subexponential.bound pos))).exists
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (n.cast_nonneg (α := ℝ))] at short
  exact volume q (L n) code (le_rpow_of_logb_le one_lt_two ((le_abs_self _).trans short))

/-- The volume bound for a fixed list size. -/
theorem eventually_largeAlphabet {R ρ : ℝ} (hR : 0 < R) (hρ : R < ρ) (h1 : ρ < 1) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q, CodeExists n q R (1 - ρ) L → LargeAlphabet ρ (ρ - R) q := by
  obtain ⟨c, pos, volume⟩ := largeAlphabet_of_short_lists hR (sub_pos.2 hρ) (by ring) h1
  have short : ∀ᶠ n : ℕ in atTop, (L : ℝ) ≤ 2 ^ (c * n) := by growth
  filter_upwards [volume, short] with n volume short q code using volume q L code short

theorem high_noise_limits : HighNoiseLimits := by
  intro L R γ hR h0 h1
  have volume : ∀ᶠ n : ℕ in atTop, R < γ → ∀ q, CodeExists n q R (1 - γ) L → LargeAlphabet γ (γ - R) q :=
    eventually_imp_distrib_left.2 fun rate => eventually_largeAlphabet hR rate h1 L
  filter_upwards [eventually_radius_le hR (1 - γ) L, volume] with n singleton volume q code
  have singleton := singleton q code
  have rate : R < γ := lt_of_mul_lt_mul_left (by linarith) L.cast_nonneg
  refine ⟨rate, ?_, (volume rate q code).1⟩
  rw [sub_le_iff_le_add, div_le_iff₀ h0]
  linarith [mul_nonneg L.cast_nonneg hR.le]

theorem example_limits : ExampleLimits := by
  obtain ⟨c, pos, volume⟩ :=
    largeAlphabet_of_short_lists (R := 1 / 2) (ε := 0.05) (ρ := 0.55) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c, pos, ?_⟩
  filter_upwards [lists_must_be_long (1 / 2) 0.05 (by norm_num) (by norm_num) (by norm_num), volume] with n lists volume q L code
  have lists := lists q L (by rwa [show (1 - 1 / 2 - 0.05 : ℝ) = 0.45 by norm_num])
  refine ⟨Nat.cast_le.1 (le_trans (by norm_num) lists), fun short => ?_⟩
  obtain ⟨q_gt, bits⟩ := volume q L (by rwa [show (1 - 0.55 : ℝ) = 0.45 by norm_num]) short
  have q_pos : (0 : ℝ) < q := lt_trans (by norm_num) q_gt
  have first : 0.45 ≤ 0.55 * logb 2 (1 / 0.55) := by numerical
  have entropy : 0.9927 ≤ binaryEntropy 0.55 := by numerical
  -- The first term of the maximum gives 9 bits. Each bound makes `2 / q` smaller, and so improves the second term.
  have improve (b : ℕ) (h : b ≤ logb 2 q) : 20 * (0.9927 - 2 / 2 ^ b) ≤ logb 2 q := by
    have := div_le_div_of_nonneg_left zero_le_two (by positivity) ((le_logb_iff_pow_le one_lt_two q_pos).1 h)
    linarith [le_of_max_le_right bits]
  exact le_trans (by norm_num) <| improve 19 <| le_trans (by norm_num) <| improve 9 <| by
    push_cast
    linarith [le_of_max_le_left bits]

end RandomLinearCodes
