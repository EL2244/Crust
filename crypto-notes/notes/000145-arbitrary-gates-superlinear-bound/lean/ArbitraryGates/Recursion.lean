import ArbitraryGates.Statements
import ArbitraryGates.Recursion.AllLevels
import ArbitraryGates.Recursion.Overhead
import Shared.LinearAlgebra.GrowthTactic
import Superlinear.DataMovement

/-! # The correlation bound (Sections 3 and 9)

By note 000139's theorem, a signed sum needs b^δ gates per bit to route arrays with addresses of `b` bits
(`routing_is_expensive`). If every level had a predictor, the recursion would do it with fewer (`all_levels`). So some
level has no predictor, though we do not learn which. -/

noncomputable section
namespace ArbitraryGates
open Complexity Filter Real Superlinear
variable {L : ℕ} {c g : ℝ}

/-- **Routing is expensive,** because it can do the look-ups and translations of the companion's Theorem 7.8, which is
our Theorem 8.3. The exponent does not depend on `L`. -/
theorem routing_is_expensive : ∃ δ > (0 : ℝ), ∀ L > 0, 4 ∣ L →
    ∀ᶠ b : ℕ in atTop, L ^ 14 ∣ b → ∀ κ, RoutesInBulk L b κ → (b : ℝ) ^ δ < κ := by
  obtain ⟨δ, _, expensive⟩ := no_cheap_data_movement
  obtain ⟨p₀, expensive⟩ := eventually_atTop.1 expensive
  refine ⟨δ / 2, by positivity, fun L pos base => ?_⟩
  obtain ⟨C, overhead⟩ := exists_overhead base pos
  have slack : ∀ᶠ b : ℕ in atTop, (C + 1) * ((b : ℝ) ^ (δ / 2) + 8) ≤ (b / 2 : ℝ) ^ δ := by growth
  filter_upwards [slack, eventually_ge_atTop (p₀ + 300)] with b slack long level κ ⟨G, arrays, routes⟩
  obtain ⟨p, multiple, large, half, short⟩ : ∃ p, 129 ∣ p ∧ p₀ ≤ p ∧ b ≤ 2 * p ∧ p < b :=
    ⟨129 * ((b - 1) / 129), by omega⟩
  obtain ⟨lookups, translations⟩ :=
    overhead b (κ + 8) _ p ((routes 1 one_pos).mono (by omega)) (by omega) (by omega) level half short
  refine lt_of_not_ge fun cheap => (expensive p large multiple _ lookups translations).not_ge ?_
  calc ((C * (κ + 8) : ℕ) : ℝ) ≤ (C + 1) * ((b : ℝ) ^ (δ / 2) + 8) := by push_cast; gcongr; linarith
    _ ≤ (b / 2 : ℝ) ^ δ := slack
    _ ≤ p ^ δ := rpow_le_rpow (by positivity) ((div_le_iff₀' two_pos).2 (mod_cast half)) (by positivity)

theorem tendsto_addressLength (base : 2 ≤ L) : Tendsto (addressLength L) atTop atTop :=
  tendsto_atTop_mono (fun t => (Nat.le_add_left t 15).trans (Nat.lt_pow_self base).le) tendsto_id

/-- If one level multiplies the cost by at most Lᶜ, then `t` levels multiply it by at most bₜᶜ. -/
theorem pow_le_addressLength (pos : 0 < L) (exponent : 0 ≤ c) (nonneg : 0 ≤ g) (slow : g ≤ L ^ c) (t : ℕ) :
    g ^ t ≤ (addressLength L t : ℝ) ^ c :=
  calc g ^ t ≤ (L ^ c : ℝ) ^ t := by gcongr
    _ = (L ^ t : ℕ) ^ c := by rw [Nat.cast_pow, rpow_pow_comm L.cast_nonneg]
    _ ≤ _ := rpow_le_rpow (by positivity) (mod_cast Nat.pow_le_pow_right pos (by omega)) exponent

/-- **Theorem 6.3.** -/
theorem correlation_bound : CorrelationBound := by
  obtain ⟨δ, _, expensive⟩ := routing_is_expensive
  obtain ⟨C, recursion⟩ := all_levels
  -- Fix L once and for all, so large that C log L ≤ L^(δ/3).
  obtain ⟨l, L, large, power, slow⟩ : ∃ l L : ℕ, 128 ≤ l ∧ L = 2 ^ l ∧ C * l ≤ (L : ℝ) ^ (δ / 3) := by
    have slow : ∀ᶠ l : ℕ in atTop, C * (l : ℝ) ≤ 2 ^ (l * (δ / 3)) := by growth
    obtain ⟨l, slow, large⟩ := (slow.and (eventually_ge_atTop 128)).exists
    exact ⟨l, _, large, rfl, by rwa [Nat.cast_pow, ← rpow_natCast_mul (by simp)]⟩
  have pos : 0 < L := power ▸ l.two_pow_pos
  have base : 4 ∣ L := power ▸ pow_dvd_pow 2 (by omega : 2 ≤ l)
  obtain ⟨κ, recursion⟩ := recursion l large L power
  have unbounded : ∀ᶠ b : ℕ in atTop, κ + 17 ≤ (b : ℝ) ^ (δ / 3) := by growth
  refine ⟨δ / 3, by positivity, L, by omega, ⟨l, power⟩, ?_⟩
  filter_upwards [(tendsto_addressLength (by omega : 2 ≤ L)).eventually ((expensive L pos base).and unbounded)]
    with t ⟨expensive, late⟩
  -- Suppose that every level has a predictor with K = b^(δ/3) gates per bit, and run the recursion.
  set K := (addressLength L t : ℝ) ^ (δ / 3) with budget
  dsimp only
  by_contra! predictors
  have routes := recursion (2 * ⌈K⌉₊ + 14) t fun j level le => by
    obtain ⟨T, blocks, predictor, s, circuit, small, correlated⟩ := predictors j level le
    refine isLuckyLevel_of_predictor pos blocks (circuit.mono ?_) correlated
    exact_mod_cast small.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg _))
  -- Then routing costs O(K²) gates per bit, which is less than K³ = b^δ.
  have := κ.cast_nonneg (α := ℝ)
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ K)
  refine (expensive ⟨_, addressLength_eq L t⟩ _ routes).not_ge ?_
  push_cast
  have levels : (C * l : ℝ) ^ t ≤ K := pow_le_addressLength pos (by positivity) (by positivity) slow t
  have square : 4 * K ≤ K * K := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc _ ≤ K * (K * K) := mul_le_mul levels (by linarith) (by positivity) (by linarith)
    _ = _ := by rw [budget, ← rpow_add', ← rpow_add'] <;> first | positivity | ring_nf

end ArbitraryGates
