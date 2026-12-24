import LogDepthKeys.Classes.Models
import LogDepthKeys.Circuits.Bridge
import Shared.LinearAlgebra.Logb

/-! # A criterion for `NC²`, in powers of two -/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

/-- It is enough to have circuits of size `2 ^ O(k)` and depth `O(k²)` once `2 ^ k` exceeds a polynomial in `n`. -/
theorem Family.mem_NC_two {g : Family} (A B : ℕ) (h : ∀ᶠ n : ℕ in atTop, ∀ k ≥ 1, n ^ A ≤ 2 ^ k →
    g.inputs n ≤ 2 ^ k ∧ Circ (coords _) (2 ^ (B * k)) (B * k ^ 2) {g.fn n}) : g ∈ Family.NC 2 := by
  refine ⟨max (2 * (A + 1) * (B + 2)) (4 * B * (A + 1) ^ 2), ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n h hn
  obtain ⟨j, hj, below, above⟩ := exists_two_pow_between hn
  obtain ⟨k, hk⟩ : ∃ k, k = j * (A + 1) := ⟨_, rfl⟩
  have pos : 1 ≤ k := hk ▸ Nat.mul_pos hj A.succ_pos
  obtain ⟨inputs, circuit⟩ := h k pos <| calc
    n ^ A ≤ n ^ (A + 1) := Nat.pow_le_pow_right (by omega) A.le_succ
    _ ≤ 2 ^ k := by rw [hk, pow_mul]; exact Nat.pow_le_pow_left below _
  refine (circuit.hasCircuit rfl).mono ?_ ?_
  · have le {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos hab
    calc _ ≤ 2 ^ (B * k + k) + 2 ^ (B * k + k) :=
          Nat.add_le_add ((Fintype.card_fin _).trans_le (inputs.trans (le (by omega)))) (le (by omega))
      _ ≤ 2 ^ (B * k + 2 * k) := (Nat.two_pow_succ _).symm.trans_le (le (by omega))
      _ = (2 ^ j) ^ ((A + 1) * (B + 2)) := by rw [hk]; ring
      _ ≤ n ^ (2 * (A + 1) * (B + 2)) := by rw [mul_assoc, pow_mul n]; exact Nat.pow_le_pow_left above _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  · have log : logb 2 (2 ^ j) ≤ logb 2 ((n : ℝ) ^ 2) :=
      logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast above)
    rw [logb_two_two_pow, logb_pow] at log
    calc _ = B * (A + 1) ^ 2 * (j : ℝ) ^ 2 := by rw [hk]; push_cast; ring
      _ ≤ B * (A + 1) ^ 2 * ((2 : ℕ) * logb 2 n) ^ 2 := by gcongr
      _ = (4 * B * (A + 1) ^ 2 : ℕ) * logb 2 n ^ 2 := by push_cast; ring
      _ ≤ _ := by rw [rpow_two]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_right _ _)) (sq_nonneg _)

end LogDepthKeys
