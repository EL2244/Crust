import WorstCaseEquivalence.Scheme.StandardNotions
import WorstCaseEquivalence.Background.Threshold
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Entropy.Binary

/-!
# The two ends of the range of Theorem 1.1

For `q > n ^ (34 n)` there is nothing to search. For `q ≥ n ^ θ` with `θ ≥ 68`, the search has size at most
`2 ^ (h₂(34 / θ) n)`, where `h₂` is the binary entropy, and the coefficient tends to zero as `θ` grows.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Filter Real

variable {n q : ℕ}

theorem κ₀_eq_zero (prime : q.Prime) (huge : n ^ (34 * n) < q) : κ₀ n q = 0 :=
  Nat.lt_one_iff.1 (not_le.1 fun h => huge.not_ge (by simpa using (le_κ₀_iff prime.one_lt).1 h))

theorem searchSize_eq_one (prime : q.Prime) (huge : n ^ (34 * n) < q) : searchSize n q = 1 := by
  simp [searchSize, κ₀_eq_zero prime huge]

theorem logb_searchSize_le {θ : ℕ} {δ : ℝ} (two : 2 ≤ n) (large : n ^ θ ≤ q) (pos : 0 < δ) (half : δ ≤ 1 / 2)
    (high : 34 ≤ δ * θ) : logb 2 (searchSize n q) ≤ binaryEntropy δ * n := by
  have log_pos : 0 < logb 2 n := logb_pos one_lt_two (by exact_mod_cast two)
  have log_le : θ * logb 2 n ≤ logb 2 q := by
    rw [← logb_pow]
    exact logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast large)
  have few : (κ₀ n q : ℝ) ≤ δ * n := by
    have nonneg : 0 ≤ logb 2 q := le_trans (by positivity) log_le
    refine (Nat.floor_le (by positivity)).trans (div_le_of_le_mul₀ nonneg (by positivity) ?_)
    calc _ ≤ δ * θ * n * logb 2 n := by gcongr
      _ = δ * n * (θ * logb 2 n) := by ring
      _ ≤ _ := by gcongr
  rw [logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 (by simp [searchSize, Finset.sum_range_succ'])), searchSize, mul_comm]
  exact_mod_cast sum_choose_le_two_rpow_binaryEntropy pos.le half (few.trans_eq (mul_comm ..))

/-- Above `n ^ (34 n)`, every high enough power of `log n` is in the range. -/
theorem inRange_polylog (c₁ c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ) (K : GivenField), n ^ (34 * n) < K.q →
    logb 2 (Nat.card K) ≤ n ^ a → InRange a c₁ n K (logb 2 n ^ (c₁ + c)) := by
  have bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ logb 2 n ∧ logb 2 n ^ (c₁ + c) ≤ n := by growth
  filter_upwards [bounds, eventually_gt_atTop 0] with n bounds pos a K huge size
  refine ⟨(Nat.le_self_pow (by omega) n).trans_lt huge, size, ?_, bounds.2⟩
  rw [searchSize_eq_one Fact.out huge, Nat.cast_one, logb_one, zero_add]
  exact pow_le_pow_right₀ bounds.1 (by omega)

/-- Above a high enough power of `n`, any given fraction of `n` is in the range. -/
theorem inRange_linear (c₁ : ℕ) {α : ℝ} (pos : 0 < α) (le : α ≤ 1) : ∃ power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ) (K : GivenField),
    n ^ power ≤ K.q → logb 2 (Nat.card K) ≤ n ^ a → InRange a c₁ n K (α * n) := by
  obtain ⟨δ, δ_pos, half, entropy⟩ := exists_binaryEntropy_le (half_pos pos)
  obtain ⟨θ, high⟩ := exists_nat_ge (34 / δ)
  have polylog : ∀ᶠ n : ℕ in atTop, logb 2 n ^ c₁ ≤ α / 2 * n := by growth
  refine ⟨θ + 2, ?_⟩
  filter_upwards [polylog, eventually_ge_atTop 2] with n polylog two a K large size
  have search := logb_searchSize_le two large δ_pos half (by rw [div_le_iff₀ δ_pos] at high; push_cast; linarith)
  have := mul_le_mul_of_nonneg_right (entropy δ δ_pos.le le_rfl) n.cast_nonneg
  exact ⟨(lt_self_pow₀ two (by omega)).trans_le large, size, by linarith, mul_le_of_le_one_left n.cast_nonneg le⟩

theorem Hard.mono {K : GivenField} {s t : ℝ} (hard : Hard K n s) (le : t ≤ s) : Hard K n t :=
  fun ⟨solver, size, solves⟩ => hard ⟨solver, size.mono (Nat.floor_mono (rpow_le_rpow_of_exponent_le one_le_two le)), solves⟩

theorem Secure.mono {s t : ℝ} (secure : Secure n s) (le : t ≤ s) : Secure n t := fun A small =>
  have size := Nat.floor_mono (rpow_le_rpow_of_exponent_le one_le_two le)
  (secure A ⟨small.1.mono size, small.2.mono size⟩).trans_le (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg le))

theorem polynomially_cpa (secure : ∀ᶠ n in atTop, Secure n (logb 2 n ^ 2)) : Polynomially fun n => (scheme n).CPA := fun c => by
  have beyond : ∀ᶠ n : ℕ in atTop, 2 * (n ^ c : ℕ) ≤ (2 : ℝ) ^ logb 2 n ^ 2 := by growth
  filter_upwards [secure, beyond, eventually_gt_atTop 0] with n secure beyond _
  refine (secure.cpa beyond).mono le_rfl ?_
  rwa [rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]

theorem MainTheorem.hugeCharacteristic (main : MainTheorem) : HugeCharacteristic := fun babai a K fields hard => by
  suffices secure : ∀ c : ℕ, ∀ᶠ n in atTop, Secure n (logb 2 n ^ c) from
    ⟨secure, polynomially_cpa (secure 2), encryptionExists_of_cpa (polynomially_cpa (secure 2))⟩
  intro c
  obtain ⟨c₀, c₁, pos, main⟩ := main babai
  have beyond : ∀ᶠ n : ℕ in atTop, logb 2 n ^ c ≤ logb 2 n ^ (c₁ + (c + 1)) / c₀ := by growth
  filter_upwards [main a, fields, hard (c₁ + (c + 1)), inRange_polylog c₁ (c + 1), beyond] with n main field hard range beyond
  exact (main _ _ (range a _ field.1 field.2) hard).mono beyond

theorem MainTheorem.polynomialCharacteristic (main : MainTheorem) : PolynomialCharacteristic := fun babai α pos => by
  obtain ⟨c₀, c₁, _, main⟩ := main babai
  obtain ⟨power, range⟩ := inRange_linear c₁ (lt_min pos one_pos) (min_le_right α 1)
  refine ⟨power, min α 1 / c₀, by positivity, fun a => ?_⟩
  filter_upwards [main a, range] with n main range K large size hard
  rw [div_mul_eq_mul_div]
  exact main K _ (range a K large size) (hard.mono (by gcongr; exact min_le_left α 1))

end WorstCaseEquivalence
