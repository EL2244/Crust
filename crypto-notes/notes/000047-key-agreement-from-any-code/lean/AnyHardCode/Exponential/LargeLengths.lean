import AnyHardCode.Exponential.Layouts.Likely
import AnyHardCode.Exponential.Parameters
import Shared.LinearAlgebra.GrowthTactic

/-! # The parameters fit once the length is large -/

noncomputable section
namespace AnyHardCode.Exponential
open Filter Real

variable {q : ℕ} (pos : 0 < q)
include pos

/-- `Õ(h^k)` is `Õ(n^(k/2))`, and one more logarithm absorbs all constants. -/
theorem eventually_soft_le (M c k : ℕ) : ∀ᶠ n : ℕ in atTop,
    M * ((halfLog q n + 2) ^ c * 2 ^ (k * halfLog q n) : ℕ) ≤ (n : ℝ) ^ (k / 2 : ℝ) * logb 2 n ^ (c + 1) := by
  have large : ∀ᶠ n : ℕ in atTop,
    M * ((halfLog q n + 2) ^ c * √(4 * (n * q + 1)) ^ k) ≤ (n : ℝ) ^ (k / 2 : ℝ) * logb 2 n ^ (c + 1) := by growth
  filter_upwards [large] with n large
  have root : (2 : ℝ) ^ halfLog q n ≤ √(4 * (n * q + 1)) :=
    le_sqrt_of_sq_le (by rw [← pow_mul']; exact mod_cast two_pow_halfLog_le q n)
  push_cast
  grw [pow_mul', root, large]

/-- `Õ(h^4)` is `Õ(n²)`. -/
theorem eventually_messages_le (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    ((halfLog q n + 2) ^ c * 2 ^ (4 * halfLog q n) : ℕ) ≤ (n : ℝ) ^ 2 * logb 2 n ^ (c + 1) := by
  filter_upwards [eventually_soft_le pos 1 c 4] with n
  norm_num

/-- `Õ(l σ h^13)` is `Õ(l σ n^6.5)`. -/
theorem eventually_bits_le (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ l ≥ 1, ∀ σ ≥ 1,
    ((l + 1) * (2 * (σ + 1) * ((halfLog q n + 2) ^ c * 2 ^ (13 * halfLog q n))) : ℕ) ≤
      l * σ * (n : ℝ) ^ (6.5 : ℝ) * logb 2 n ^ (c + 1) := by
  filter_upwards [eventually_soft_le pos 8 c 13] with n le l hl σ hσ
  generalize (halfLog q n + 2) ^ c * 2 ^ (13 * halfLog q n) = bits at le ⊢
  calc _ ≤ ((2 * l * (2 * (2 * σ) * bits) : ℕ) : ℝ) := by gcongr <;> omega
    _ ≤ _ := by norm_num at le ⊢; linear_combination l * σ * le

/-- The parameters of a random layout fit, with a window of `d = α n / log n` columns. -/
theorem eventually_parameters (F : Type) [Field F] (ℓ : ℕ) {α : ℝ} (hα : 0 < α) : ∀ᶠ n : ℕ in atTop, ∃ d : ℕ,
    d * logb 2 n ≤ α * n ∧ Layout.Parameters F n (cells (halfLog q n)) ℓ d (rarity (halfLog q n)) := by
  have all : ∀ᶠ n : ℕ in atTop, 0 < logb 2 n ∧ 172 + 4 * (ℓ * Nat.card Fˣ) ≤ rarity (halfLog q n) ∧
      n ≤ 2 ^ rarity (halfLog q n) ∧ (cells (halfLog q n) + 1) * rarity (halfLog q n) ^ (13 * ℓ + 27) ≤ n ∧
      7 * n ≤ ⌊α * n / logb 2 n⌋₊ * rarity (halfLog q n) ∧ ℓ * ⌊α * n / logb 2 n⌋₊ ≤ n := by
    simp only [cells, Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    growth
  filter_upwards [all] with n ⟨log_pos, large, log_le, room, window, few⟩
  exact ⟨_, (le_div_iff₀ log_pos).1 (Nat.floor_le (by positivity)), large, log_le, room, window, few⟩

end AnyHardCode.Exponential
