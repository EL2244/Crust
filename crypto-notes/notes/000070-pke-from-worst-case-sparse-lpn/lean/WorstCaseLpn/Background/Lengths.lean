import WorstCaseLpn.Background.Scales

/-! # From scales back to the paper's lengths -/

noncomputable section
namespace WorstCaseLpn.SparseLPN
open Complexity Cryptography Filter

variable {P : SparseLPN} {Q : ℕ → ℕ → Prop}

/-- For a length `2 ^ y`, take a scale `2 ^ z` with `z` a small constant fraction of `y`. -/
theorem Gives.at_length (h : P.Gives Q) (d : ℕ) : ∃ F, ∀ᶠ y in atTop, ∃ z, d * (z + 1) ≤ y ∧ y ≤ F * z ∧
    ∀ K, (∀ u, y ≤ F * u → u ≤ y → P.Hard (2 ^ u) (2 ^ (K + y))) → Q (2 ^ z) (2 ^ K) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨start, h⟩ := eventually_atTop.1 h
  have pos := (c + 2 * d).succ_pos
  refine ⟨2 * (c + 2 * d + 1), (eventually_ge_atTop ((start + 1) * (c + 2 * d + 1))).mono fun y large => ?_⟩
  obtain ⟨z, late, lower, upper⟩ : ∃ z, start + 1 ≤ z ∧ (c + 2 * d + 1) * z ≤ y ∧ y < (c + 2 * d + 1) * (z + 1) :=
    ⟨_, (Nat.le_div_iff_mul_le pos).2 large, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ pos⟩
  have : c ≤ c * z := Nat.le_mul_of_pos_right c (by omega)
  have : d ≤ d * z := Nat.le_mul_of_pos_right d (by omega)
  have below : c * z + d * (z + 1) ≤ y := by linarith [z.zero_le]
  have above : y ≤ 2 * (c + 2 * d + 1) * z := by linarith [start.zero_le]
  exact ⟨z, by omega, above, fun K hard => h z (by omega) K (fun u lo hi =>
    (hard u (above.trans (Nat.mul_le_mul_left _ lo)) (by omega)).mono (Nat.pow_le_pow_right two_pos (by omega))) _ le_rfl⟩

/-- Subexponential hardness without real exponents, and with room for any reduction. -/
theorem SubexponentiallyHard.with_room (hard : P.SubexponentiallyHard) :
    ∃ s > 0, ∀ c, ∀ᶠ u in atTop, P.Hard (2 ^ u) (2 ^ (c * (2 ^ (u / s) + u))) := by
  obtain ⟨δ, pos, hard⟩ := hard
  obtain ⟨s, small⟩ := exists_nat_one_div_lt (half_pos pos)
  refine ⟨s + 1, s.succ_pos, fun c => ?_⟩
  filter_upwards [hard, show ∀ᶠ u : ℕ in atTop, c * ((2 : ℝ) ^ (δ / 2 * u) + u) ≤ 2 ^ (δ * u) by growth] with u hard room
  have level : (2 : ℝ) ^ (u / (s + 1)) ≤ 2 ^ (δ / 2 * u) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.cast_div_le.trans ?_)
    rw [div_eq_inv_mul, ← one_div, Nat.cast_succ]
    gcongr
  refine hard.mono (Nat.le_floor ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans (by push_cast; gcongr c * (?_ + _)) room)

end WorstCaseLpn.SparseLPN
