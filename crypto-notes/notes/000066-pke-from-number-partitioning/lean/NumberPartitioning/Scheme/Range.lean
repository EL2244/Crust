import NumberPartitioning.Scheme.Basic

/-! # The range of the adversary's size `B` in Theorem 4.2 -/

namespace NumberPartitioning

theorem le_rpow_iff {m B : ℕ} : (B : ℝ) ≤ 2 ^ (m / 100 : ℝ) ↔ B ^ 100 ≤ 2 ^ m := by
  rw [div_eq_mul_inv, Real.rpow_natCast_mul zero_le_two,
    Real.le_rpow_inv_iff_of_pos B.cast_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]
  exact_mod_cast Iff.rfl

/-- `1000 ≤ m ≤ B ≤ 2 ^ (m / 100)`, so that `B` swallows small factors while its powers stay far below `2 ^ m`. -/
structure Moderate (m B : ℕ) : Prop where
  m_large : 1000 ≤ m
  m_le : m ≤ B
  small : B ^ 100 ≤ 2 ^ m

namespace Moderate
variable {m B : ℕ} (h : Moderate m B)
include h

theorem pos : 0 < B := by have := h.m_large; have := h.m_le; omega

theorem le_rpow : (B : ℝ) ≤ 2 ^ (m / 100 : ℝ) := le_rpow_iff.2 h.small

theorem mul_pow_le_pow (c d : ℕ) (hc : c ≤ 1000 := by norm_num) : c * B ^ d ≤ B ^ (d + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (hc.trans (h.m_large.trans h.m_le))

theorem mul_pow_le (c d : ℕ) (hc : c ≤ 1000 := by norm_num) (hd : d < 100 := by norm_num) : c * B ^ d ≤ 2 ^ m :=
  (h.mul_pow_le_pow c d hc).trans ((Nat.pow_le_pow_right h.pos hd).trans h.small)

theorem negligible (c d : ℕ) (hc : c ≤ 1000 := by norm_num) (hd : d < 100 := by norm_num) :
    c * (1 / 2 ^ m) ≤ 1 / (B : ℝ) ^ d := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (pow_pos (Nat.cast_pos.2 h.pos) d), one_mul]
  exact_mod_cast h.mul_pow_le c d hc hd

/-- Losing a factor `B ^ 50` leaves `m / 2` of `m` bits. -/
theorem div_le_half_bits {n d : ℕ} (hn : n ≤ B ^ d) (hd : d ≤ 50 := by norm_num) : (n / 2 ^ m : ℝ) ≤ 2 ^ (-(m / 2 : ℝ)) := by
  have square : (n : ℝ) ^ 2 ≤ 2 ^ m := by
    have := Nat.pow_le_pow_left (hn.trans (Nat.pow_le_pow_right h.pos hd)) 2
    rw [← pow_mul] at this
    exact_mod_cast this.trans h.small
  have root : (2 : ℝ) ^ m = (2 ^ (m / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.rpow_add two_pos, add_halves, Real.rpow_natCast]
  have positive : (0 : ℝ) < 2 ^ (m / 2 : ℝ) := Real.rpow_pos_of_pos two_pos _
  rw [root] at square ⊢
  rw [Real.rpow_neg zero_le_two, div_le_iff₀ (pow_pos positive 2), sq, inv_mul_cancel_left₀ positive.ne']
  exact le_of_pow_le_pow_left₀ two_ne_zero positive.le square

end Moderate

namespace Parameters

/-- `max(R, m ^ k) ≤ B ≤ 2 ^ (m / 100)`. -/
structure InRange (P : Parameters) (B : ℕ) : Prop extends Moderate P.m B where
  R_le : P.R ≤ B
  pow_le : P.m ^ P.k ≤ B

variable {P : Parameters} {B : ℕ}

theorem InRange.of_pow (lower : max P.R (P.m ^ P.k) ≤ B) (upper : B ^ 100 ≤ 2 ^ P.m) : P.InRange B :=
  ⟨⟨P.m_large, (Nat.le_self_pow P.k_pos.ne' _).trans (le_of_max_le_right lower), upper⟩, le_of_max_le_left lower,
    le_of_max_le_right lower⟩

theorem InRange.of_two_pow {ℓ : ℕ} (lower : max P.R (P.m ^ P.k) ≤ 2 ^ ℓ) (upper : 100 * ℓ ≤ P.m) : P.InRange (2 ^ ℓ) :=
  .of_pow lower (by rw [← pow_mul']; exact Nat.pow_le_pow_right two_pos upper)

theorem InRange.of_rpow (lower : max P.R (P.m ^ P.k) ≤ B) (upper : (B : ℝ) ≤ 2 ^ (P.m / 100 : ℝ)) : P.InRange B :=
  .of_pow lower (le_rpow_iff.1 upper)

theorem InRange.two_mul_m_le (h : P.InRange B) : 2 * P.m ≤ B := by
  have enough : 2 * P.m ≤ P.R * P.γ ^ 2 := (div_le_iff₀ (pow_pos P.γ_pos 2)).1 P.R_large
  have : (2 * P.m : ℝ) ≤ P.R := enough.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ P.γ_pos.le P.γ_le_one))
  exact le_trans (by exact_mod_cast this) h.R_le

theorem InRange.R_le_two_pow (h : P.InRange B) : P.R ≤ 2 ^ P.m := h.R_le.trans (by simpa using h.mul_pow_le 1 1)

end Parameters
end NumberPartitioning
