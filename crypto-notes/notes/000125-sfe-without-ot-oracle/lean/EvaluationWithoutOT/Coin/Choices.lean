import EvaluationWithoutOT.Coin.Bias
import EvaluationWithoutOT.Dealer.Levels

/-! # The three dealers of Theorems 1.2 and 1.3 and Corollary 9.6 -/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Dealer Filter Shared

/-- If the keys have only `O(log κ)` bits for each level, then whoever can afford the top level can try them all. -/
theorem Parameters.oneMoreLevel (P : Parameters) (short : P.exponent = P.levels) : OneMoreLevel P.dealer Set.univ :=
  oneMoreLevel_of_short_keys P.poly_base (PolyBounded.id.pow 2) fun κ => by
    simp only [Parameters.dealer, bitsFor, pow_mul, short]
    exact Nat.pow_le_pow_left (Nat.le_add_right ..) 2

variable {R L : ℕ → ℕ} (pos : ∀ κ, 0 < R κ) (poly : PolyBounded R) (grows : Tendsto L atTop atTop)

/-- For Theorem 1.2: short keys and `L` levels, with one leak in each. -/
def oneLeak : Parameters where
  R := R
  levels κ := min (L κ) κ
  groups _ := 1
  exponent κ := min (L κ) κ
  R_pos := pos
  poly_R := poly
  poly_levels := PolyBounded.id.min_right
  poly_groups := .const 1
  poly_exponent := PolyBounded.id.min_right
  leaks := by filter_upwards [grows.eventually_ge_atTop 1, eventually_ge_atTop 1] with κ _ _; omega
  grows := tendsto_inf_atTop _ grows tendsto_id

/-- For Theorem 1.3: the same, but each level has twice as many leaks as a key has bits. -/
def manyLeaks : Parameters :=
  { oneLeak pos poly grows with
    groups := fun κ => 2 * bitsFor κ (min (L κ) κ)
    poly_groups := (PolyBounded.const 2).mul (oneLeak pos poly grows).poly_bits
    leaks := (oneLeak pos poly grows).leaks.mono fun κ ⟨(levels : 0 < min (L κ) κ), _⟩ =>
      ⟨levels, by unfold bitsFor; positivity⟩ }

/-- For Corollary 9.6: long keys and a single leak. -/
def oneLevel : Parameters where
  R := R
  levels _ := 1
  groups _ := 1
  exponent κ := κ
  R_pos := pos
  poly_R := poly
  poly_levels := .const 1
  poly_groups := .const 1
  poly_exponent := .id
  leaks := .of_forall fun _ => ⟨Nat.one_pos, Nat.one_pos⟩
  grows := tendsto_id

theorem oneLeak_bias : ∀ᶠ κ in atTop, (oneLeak pos poly grows).biasBound κ ≤ 16000 * (L κ : ℝ) ^ 2 / R κ := by
  filter_upwards with κ
  simp only [Parameters.biasBound, oneLeak, Nat.cast_one, one_mul]
  grw [min_le_left]

theorem manyLeaks_bias :
    ∀ᶠ κ : ℕ in atTop, (manyLeaks pos poly grows).biasBound κ ≤ 128000 * (L κ : ℝ) ^ 3 * Real.logb 2 κ / R κ := by
  filter_upwards [eventually_ge_atTop 2] with κ two
  have log : Nat.log 2 κ + 1 ≤ 2 * Nat.log 2 κ := by have := Nat.log_pos Nat.one_lt_two two; omega
  have levels := min_le_left (L κ) κ
  have whole : 16000 * (2 * bitsFor κ (min (L κ) κ) * min (L κ) κ ^ 2) ≤ 128000 * L κ ^ 3 * Nat.log 2 κ :=
    calc _ ≤ 16000 * (2 * (2 * Nat.log 2 κ * L κ * 2) * L κ ^ 2) := by unfold bitsFor; gcongr
      _ = _ := by ring
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (R κ))
  calc _ ≤ 128000 * (L κ : ℝ) ^ 3 * Nat.log 2 κ := by exact_mod_cast whole
    _ ≤ _ := by gcongr; exact Real.natLog_le_logb κ 2

theorem oneLevel_bias : ∀ᶠ κ in atTop, (oneLevel pos poly).biasBound κ ≤ 16000 / R κ :=
  .of_forall fun κ => by simp [Parameters.biasBound, oneLevel]

end EvaluationWithoutOT.Coin
