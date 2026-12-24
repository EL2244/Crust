import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.GrowthTactic

/-!
# Choosing parameters

The arguments use whole numbers, and the statements use real ones. These lemmas pass between them.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Real Filter

/-- The fraction of the entries that may be changed, the paper's `ε₀`. -/
def sparsity : ℝ := 1 / 2 ^ 256 / 3

theorem sparsity_pos : 0 < sparsity := by unfold sparsity; positivity

theorem sparsity_le_one : sparsity ≤ 1 := by unfold sparsity; norm_num

/-- The number of binary digits of `x` is `O(log x)`. -/
theorem exists_digits {x : ℝ} (h : 2 ≤ x) : ∃ r : ℕ, 1 ≤ r ∧ x < 2 ^ r ∧ r ≤ 2 * logb 2 x := by
  have one := one_le_logb one_lt_two h
  refine ⟨⌊logb 2 x⌋₊ + 1, by omega, lt_pow_natFloor_logb_add_one one_lt_two x, ?_⟩
  push_cast
  linarith [Nat.floor_le (zero_le_one.trans one)]

/-- The number of samples that gives the accuracy `γ` except with probability `ε` is `O(1 / γ²)`. -/
theorem exists_sample_size {ε γ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ ε * (m * γ ^ 2) ∧ m ≤ 2 / (ε * γ ^ 2) := by
  have pos : 0 < ε * γ ^ 2 := by positivity
  have one : 1 ≤ (ε * γ ^ 2)⁻¹ := (one_le_inv₀ pos).2 (mul_le_one₀ hε' (by positivity) (pow_le_one₀ hγ.le hγ'))
  refine ⟨⌈(ε * γ ^ 2)⁻¹⌉₊, Nat.ceil_pos.2 (by positivity), ?_, Nat.ceil_le_two_mul (by linarith)⟩
  linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil (ε * γ ^ 2)⁻¹) pos.le, mul_inv_cancel₀ pos.ne']

/-- A bound `n ^ β = O(log (n s))` means that `s` is `2 ^ Ω(n ^ β)`. -/
theorem eventually_two_rpow_le {β K a : ℝ} (hβ : 0 < β) (hK : 0 < K) (ha : 0 < a) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      (n : ℝ) ^ β ≤ K * logb 2 (a * n * (s + 1)) → (2 : ℝ) ^ (c * (n : ℝ) ^ β) ≤ s := by
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  have small (b : ℝ) : ∀ᶠ n : ℕ in atTop, b + K * logb 2 n < (n : ℝ) ^ β / 2 := by growth
  filter_upwards [small (K * (logb 2 a + 1)), eventually_gt_atTop 0] with n small pos s h
  have hn : (0 : ℝ) < n := by exact_mod_cast pos
  by_contra! lt
  have : logb 2 (s + 1) ≤ 1 / (2 * K) * (n : ℝ) ^ β + 1 := by
    rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_add two_pos, rpow_one]
    linarith [one_le_rpow one_le_two (by positivity : 0 ≤ 1 / (2 * K) * (n : ℝ) ^ β)]
  rw [logb_mul (by positivity) (by positivity), logb_mul ha.ne' hn.ne'] at h
  have half : K * (1 / (2 * K) * (n : ℝ) ^ β) = (n : ℝ) ^ β / 2 := by field_simp
  linarith [mul_le_mul_of_nonneg_left this hK.le]

end ThresholdCircuits.LowerBounds
