import RandomizedEncodings.Sums.Passes
import RandomizedEncodings.Filter.Link
import Shared.Algebra.Fields.Defs

/-! # From long sums to short sums (the outcome of Section 10)

The filter gives one link for exponents of nearly `m²` bits, at the rate `2 ^ O(m log² m)`. Longer exponents are treated
in passes. -/

noncomputable section

namespace RandomizedEncodings.Sums

/-- For exponents of `e = m² 2 ^ r` bits, `O(e / m²)` links lead from any linear functional to `2 ^ O(m e)` sums of
`2 ^ O(e r)` values each, over a field whose elements have `2 e` bits. -/
theorem short_sums : ∃ C : ℕ, ∀ m ϰ ρ r : ℕ, C ≤ m → 2 ≤ m → m ^ C ≤ ϰ → C * m * Nat.log 2 m ^ 2 ≤ ρ →
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2), Fintype.card K = 2 ^ (m ^ 2 * 2 ^ (r + 1)) ∧
      Shortens K m ϰ ρ (C * m ^ 3 * 2 ^ (r + 1)) (2 ^ (r + 1)) (2 ^ (m ^ 2 * 2 ^ r))
        (2 ^ ((C + r + 2) * (m ^ 2 * 2 ^ (r + 1)))) := by
  obtain ⟨C, filter⟩ := link_of_middle
  refine ⟨C, fun m ϰ ρ r hC hm hϰ hρ => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, m ^ 2 = m + k := Nat.exists_eq_add_of_le (by nlinarith)
  have card_small := GaloisField.fintype_card 2 (m ^ 2) (by omega)
  let K := FiniteField.ExtensionOfDegree (GaloisField 2 (m ^ 2)) (2 ^ (r + 1))
  have card_large : Fintype.card K = 2 ^ (m ^ 2 * 2 ^ (r + 1)) := by
    rw [FiniteField.card_extension _ (Nat.two_pow_pos _).ne', card_small, ← pow_mul]
  have room (R : ℕ) (hR : 1 ≤ R) : m * (2 * 2 ^ (k * R)) ≤ 2 ^ (m ^ 2 * R) := by
    rw [hk, add_mul, pow_add, ← mul_assoc, mul_comm m 2]
    exact Nat.mul_le_mul_right _ <|
      (Nat.mul_le_pow (by omega) m).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right m hR))
  have one_pass : Reduces K m ϰ ρ (C * m ^ 3) 1 (2 ^ k) (2 ^ (C * (m + k))) := by
    obtain ⟨Λ, hcard, short, link⟩ := filter m hC (GaloisField 2 (m ^ 2)) K card_small (2 ^ k) Nat.one_le_two_pow
      (by have := room 1 le_rfl; rw [mul_one, mul_one] at this; exact (Nat.mul_le_mul_left _ (by omega)).trans this)
    exact ⟨Λ, hcard, hk ▸ short, fun Y χ H hH =>
      .of_link ((link Y χ H hH).mono hϰ (Nat.pow_le_pow_right two_pos hρ) subset_rfl)⟩
  have all_passes := one_pass.passes (by omega) (r + 1) (by rw [card_large, hk])
  refine ⟨K, inferInstance, inferInstance, inferInstance, card_large,
    (all_passes.shortens (by omega) Nat.one_le_two_pow (room _ Nat.one_le_two_pow) card_large.ge).mono ?_ ?_⟩
  · refine Nat.pow_le_pow_right two_pos ?_
    rw [pow_succ' 2 r, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  · rw [← pow_add, ← hk]
    exact Nat.pow_le_pow_right two_pos (le_of_eq (by ring))

end RandomizedEncodings.Sums
