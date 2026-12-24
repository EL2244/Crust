import NearLinearGoldreich.Statements
import NearLinearGoldreich.FixedParameters
import NearLinearGoldreich.Parities
import NearLinearGoldreich.Rounds
import NearLinearGoldreich.Shallow
import NearLinearGoldreich.Hint
import NearLinearGoldreich.Scheme

/-! # The theorem from its five steps (Section 6.5)

                                       ┌→ arrays that split  (Rounds)  ─┐
    either assumption → noisy parities ┼→ a shallow weak PRF (Shallow) ─┼→ encryption (Scheme)
                          (Parities)   └→ a hard hint problem (Hint)   ─┘

The main idea is in `Rounds`, and in the identity `Shorten` on which it rests. -/

namespace NearLinearGoldreich
open Filter
open Real (logb)

theorem main_theorem : MainTheorem := by
  -- The identities fix how wide the sets of coordinates must be, this fixes the scheme, and the scheme fixes ξ.
  obtain ⟨c, split⟩ := split_of_parities
  obtain ⟨g, hg, _, _, _, E, fast, size, secure⟩ := general_construction c
  refine ⟨1 / (2 * g : ℕ), by positivity, _, _, _, E, fast, size, fun hard => ?_⟩
  have parities : Parities (2 * g) := parities_of_assumption (by omega) hard
  exact secure (split g hg parities) (shallow_of_parities hg parities) (hint_at_all_levels (by omega) parities)

theorem headline : Headline := by
  obtain ⟨ξ, hξ, _, _, _, E, fast, -, secure⟩ := main_theorem
  refine ⟨ξ, hξ, fun m stretch k pos hard => ⟨_, _, _, E, fast, secure ?_⟩⟩
  rcases hard with ⟨P, hard⟩ | ⟨η, half, nonneg, hard⟩
  · exact .inl (assumption_of_predicate stretch hard)
  · exact .inr (assumption_of_constant_noise hξ stretch pos nonneg half hard)

/-! ## How small the stretch is -/

theorem tendsto_logb : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

theorem less_than_polynomial_stretch : LessThanPolynomialStretch := fun ξ hξ => by
  have falls : Tendsto (fun n : ℕ => 1 / logb 2 n ^ ξ) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hξ).comp tendsto_logb)
  have below {σ : ℝ} (hσ : 1 < σ) : ∀ᶠ n : ℕ in atTop, ⌈(n : ℝ) ^ (1 + 1 / logb 2 n ^ ξ)⌉₊ ≤ (n : ℝ) ^ σ := by
    obtain ⟨δ, pos, rfl⟩ : ∃ δ > 0, σ = δ + (1 + δ) := ⟨(σ - 1) / 2, by linarith, by ring⟩
    filter_upwards [falls.eventually_le_const pos, eventually_ge_atTop 1,
      ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with n small one two
    replace one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 one
    calc (⌈(n : ℝ) ^ (1 + 1 / logb 2 n ^ ξ)⌉₊ : ℝ) ≤ ⌈(n : ℝ) ^ (1 + δ)⌉₊ := by gcongr
      _ ≤ 2 * (n : ℝ) ^ (1 + δ) := Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_rpow one (by linarith)))
      _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) := mul_le_mul_of_nonneg_right two (by positivity)
      _ = _ := (Real.rpow_add (by linarith) ..).symm
  exact ⟨_, (below one_lt_two).mono fun n few => ⟨Nat.le_ceil _, mod_cast few⟩, fun σ => below⟩

theorem explicit_case : ExplicitCase := fun j => by
  obtain ⟨ξ, hξ, enough⟩ := headline
  have slow : ∀ᶠ x : ℝ in atTop, 1 / x ^ ξ ≤ 1 / logb 2 x ^ j := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop j hξ).bound (pow_pos (Real.log_pos one_lt_two) j), eventually_gt_atTop 1]
      with x small large
    refine one_div_le_one_div_of_le (pow_pos (Real.logb_pos one_lt_two large) j) ?_
    rw [Real.rpow_natCast, Real.norm_of_nonneg (show 0 ≤ x ^ ξ by positivity)] at small
    rw [logb, div_pow, div_le_iff₀' (pow_pos (Real.log_pos one_lt_two) j)]
    exact (Real.le_norm_self _).trans small
  exact enough.mono (tendsto_logb.eventually slow)

end NearLinearGoldreich
