import BlockCiphers.ShortWitnesses.Summation.FieldSizesAlongStages

/-! # The fields of the stages -/

namespace CircuitMinimization.Sums
open Finset Pke.Kdm

/-- Stage r uses polynomials in m variables over the field with 2^(ν r) elements, so it can sum 2^(m ν r) bits. The numbers ν r fall by a
factor of about 1 - 1/m, which makes them small after m Δ stages and keeps their sum linear in ρ. -/
theorem schedule {m Δ N ρ : ℕ} (hm : 4 ≤ m) (square : m * m ≤ N) (cube : m * (m * Δ) ≤ 4 * N) (hN : N ≤ ρ) (hρ : ρ ≤ 2 ^ Δ) :
    ∃ ν : ℕ → ℕ, ρ ≤ m * ν 0 ∧ m * ν (m * Δ) ≤ 4 * N ∧ ∑ r ∈ range (m * Δ), (2 * ν r + 1) ≤ 45 * ρ ∧
      ∀ r, 1 ≤ ν r ∧ ν r ≤ ρ ∧ m * ν r ≤ 3 * ρ ∧ m * 2 ^ m * 2 ^ ((m - 1) * ν r) ≤ 2 ^ (m * ν (r + 1)) := by
  have pos : 1 ≤ m := by omega
  obtain ⟨ν₀, start, lower, upper⟩ : ∃ ν₀, 2 * m ≤ ν₀ ∧ ρ ≤ m * ν₀ ∧ m * ν₀ ≤ 3 * ρ := by
    have := Nat.div_add_mod ρ m
    have := Nat.mod_lt ρ pos
    have := Nat.le_mul_self m
    refine ⟨ρ / m + 2 * m, Nat.le_add_left .., ?_⟩
    rw [mul_add, mul_left_comm]
    omega
  have small : ν₀ ≤ ρ := by have := Nat.mul_le_mul_right ν₀ hm; omega
  refine ⟨nu m ν₀, lower, ?_, ?_, fun r => ?_⟩
  · have last := Nat.mul_le_mul_left m (nu_le pos start ((small.trans hρ).trans (Nat.le_mul_of_pos_left _ pos)) le_rfl)
    rw [mul_left_comm m 4] at last
    omega
  · have total := sum_nu_le pos start (m * Δ)
    rw [mul_assoc 3] at total
    refine (sum_le_sum (g := fun r => 3 * nu m ν₀ r) fun r _ => ?_).trans ?_
    · have := le_nu pos start r
      show _ ≤ 3 * nu m ν₀ r
      omega
    · rw [← mul_sum]
      omega
  · have falls : nu m ν₀ r ≤ ν₀ := nu_antitone pos start r.zero_le
    have := le_nu pos start r
    exact ⟨by omega, falls.trans small, (Nat.mul_le_mul_left m falls).trans upper, positions_le pos r⟩

end CircuitMinimization.Sums
