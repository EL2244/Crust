import CipherToDecoding.Cipher.Family
import CipherToDecoding.LowerBound.OneLength
import CipherToDecoding.Statements

/-!
# A fixed bit cannot be interpolated from both ends

The argument of Section 17 is put together at one block length in `LowerBound/OneLength.lean`. This file chooses its
parameters for `y log n + O(1)` rounds and `2 ^ n ^ α` texts: the last step brings the order down to `n ^ θ`, by means
of `n ^ κ` places.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Filter Function LowerBound

namespace LowerBound
variable {y α β κ : ℝ}

/-- Theorem 17.2 applies with `n ^ κ` places, for every `κ` between `α` and `min(1, 1 + y - 2 α)`. -/
theorem eventually_parameters (E : Family y) (α_pos : 0 < α) (α_lt_y : α < y) (α_lt_κ : α < κ) (κ_lt : κ < 1)
    (κ_lt' : κ < 1 + y - 2 * α) : ∀ᶠ i in atTop,
      ∃ c e, Parameters (E.member i) ⌊((E.member i).n : ℝ) ^ α⌋₊ ⌊((E.member i).n : ℝ) ^ κ⌋₊ c e := by
  obtain ⟨θ, ⟨θ_pos, θ_gt⟩, θ_lt, θ_lt'⟩ : ∃ θ, (0 < θ ∧ κ + α - 1 < θ) ∧ θ < α ∧ θ < y - α := by
    simpa only [max_lt_iff, lt_min_iff] using exists_between (a₁ := max 0 (κ + α - 1)) (a₂ := min α (y - α))
      (max_lt (lt_min α_pos (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨C, C_pos, degree⟩ := E.exists_degree_bounds
  obtain ⟨c₀, bounded⟩ := E.exists_bounded
  have large : ∀ᶠ n : ℕ in atTop, 0 < ⌊(n : ℝ) ^ α⌋₊ ∧ ⌊(n : ℝ) ^ α⌋₊ < ⌊(n : ℝ) ^ κ⌋₊ ∧ c₀ * Nat.log 2 n ≤ n ∧
      C * (2 * (n : ℝ) ^ α * (n : ℝ) ^ θ * 2 ^ 2) ≤ (n : ℝ) ^ y ∧
      4 * (2 * ⌊(n : ℝ) ^ κ⌋₊ * (⌊2 * (2 * (n : ℝ) ^ (α - θ))⌋₊ + 18 + 1)) ≤ n := by
    growth
  filter_upwards [E.tendsto_n.eventually large] with i ⟨Q_pos, places, rounds_le, rounds, fits⟩
  replace rounds_le := (bounded i).rounds.trans rounds_le
  replace rounds := le_of_mul_le_mul_left (rounds.trans (degree i).2) C_pos
  generalize E.member i = E at Q_pos places rounds_le rounds fits ⊢
  have one : (1 : ℝ) ≤ E.n := by exact_mod_cast NeZero.pos E.n
  obtain ⟨a, low, high⟩ : ∃ a, ⌊(E.n : ℝ) ^ α⌋₊ < 2 ^ a ∧ 2 ^ a ≤ 2 * ⌊(E.n : ℝ) ^ α⌋₊ :=
    ⟨_, Nat.lt_pow_succ_log_self one_lt_two _, by have := Nat.pow_log_le_self 2 Q_pos.ne'; rw [Nat.pow_succ]; omega⟩
  have high' : (2 : ℝ) ^ a ≤ 2 * (E.n : ℝ) ^ α :=
    le_trans (by exact_mod_cast high) (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
  obtain ⟨c, e, rfl, hc, he⟩ := exists_split a (Real.one_le_rpow one θ_pos.le)
    (one_le_mul_of_one_le_of_one_le one_le_two (Real.one_le_rpow one (sub_nonneg.2 θ_lt.le)))
    (high'.trans_eq (by rw [mul_left_comm, ← Real.rpow_add (by linarith), add_sub_cancel]))
  refine ⟨c, e, low, high, ?_, rounds_le, places, ?_⟩
  · refine (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (le_trans ?_ rounds)
    rw [pow_add _ _ 2, pow_add _ _ c]
    exact mul_le_mul_of_nonneg_right (mul_le_mul high' hc (by positivity) (by positivity)) (by positivity)
  · have he : 2 ^ e ≤ ⌊2 * (2 * (E.n : ℝ) ^ (α - θ))⌋₊ := Nat.le_floor (by push_cast; exact he)
    exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.add_le_add_right he (18 + 1)))).trans fits

/-- With `n ^ κ` places the error outweighs the number of texts, of models, and of errors that a model tolerates. -/
theorem eventually_total_le (α_pos : 0 < α) (β_pos : 0 < β) (α_lt : α < κ) (β_lt : β < κ) :
    ∀ᶠ n : ℕ in atTop, subexp β n * (Real.exp (8 * (n : ℝ) ^ β) * (2 * error n ⌊(n : ℝ) ^ α⌋₊ ⌊(n : ℝ) ^ κ⌋₊)) +
      error n ⌊(n : ℝ) ^ α⌋₊ ⌊(n : ℝ) ^ κ⌋₊ ≤ 1 / 2 ^ (n : ℝ) ^ β := by
  growth

end LowerBound

/-- **Corollary 17.3.** -/
theorem fixed_bit_cannot_be_interpolated : FixedBitCannotBeInterpolated := by
  rintro y α β E ⟨α_pos, α_lt⟩ ⟨β_pos, β_lt⟩ α_lt_y few_pairs few_models
  obtain ⟨κ, ⟨α_lt_κ, β_lt_κ⟩, κ_lt, κ_lt'⟩ : ∃ κ, (α < κ ∧ β < κ) ∧ κ < 1 ∧ κ < 1 + y - 2 * α := by
    simpa only [max_lt_iff, lt_min_iff] using exists_between (a₁ := max α β) (a₂ := min 1 (1 + y - 2 * α))
      (max_lt (lt_min α_lt (by linarith)) (lt_min β_lt few_models))
  filter_upwards [eventually_parameters E α_pos α_lt_y α_lt_κ κ_lt κ_lt',
    E.tendsto_n.eventually (eventually_total_le α_pos β_pos α_lt_κ β_lt_κ)] with i ⟨c, e, parameters⟩ total
  exact fun b _ _ plain cipher => (parameters.pr_both_fit b plain cipher).trans total

end CipherToDecoding
