import NoisyXor.Levels
import NoisyXor.Parities.Candidates

/-! # There are enough samples

We may spend a factor `n ^ (1 / d)` beyond the length `n` of the key. In the exponent, a batch takes 1/2 of this, the
number of votes 1/4, the short intervals and the tiny error together 1/10, and all constants and logarithms 1/40. -/

namespace NoisyXor.Parities
open Filter

/-- The conditions on the length `2 ^ u` of a block. The attacker may fail with probability `2 ^ -(2 ^ w)`, the predictor has
correlation `2 ^ -l`, and `C` is the constant for checking candidates. -/
structure Room (k d c C u w l : ℕ) : Prop where
  long : w + 2 ≤ u
  many : k + 4 ≤ 2 ^ w
  typical : C * (2 ^ w + 1) ≤ 2 ^ (u + k)
  summands : 3 * u + 1 ≤ 48 * d * l
  enough : samplesUsed k w l (2 ^ w + c * u + 4) (stretch (2 * d) u) + C * 2 ^ (u + k) * (c * u + 2 ^ w) ≤ stretch d (u + k)

theorem eventually_room (k c C : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ u in atTop, Room k d c C u ((u + k) / (20 * d * (k + 1))) (u / (8 * d)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * 2 ^ k * (2 ^ k * 2) ^ k := ⟨_, rfl⟩
  have polylog (D : ℕ) (hD : 0 < D) :
      ∀ᶠ u : ℕ in atTop, K * (c * u + 5) ^ 2 ≤ 2 ^ (u / D) ∧ C * (c * u + 5) ≤ 2 ^ (u / D) := by growth
  filter_upwards [polylog (d * 40) (by omega), eventually_ge_atTop (40 * d), eventually_ge_atTop k,
    eventually_ge_atTop ((k + 4) * (20 * d * (k + 1)))] with u ⟨small, smaller⟩ large hk larger
  -- Express all exponents by `y = u / d` and `y' = (u + k) / d`.
  have many : k + 4 ≤ (u + k) / (20 * d * (k + 1)) := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have share : (u + k) / (20 * d * (k + 1)) * (k + 1) ≤ (u + k) / d / 20 := by
    rw [← Nat.div_div_eq_div_mul, mul_comm 20, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have y_large : 40 ≤ u / d := (Nat.le_div_iff_mul_le hd).2 large
  have y_le : u / d ≤ (u + k) / d := Nat.div_le_div_right (by omega)
  have y'_le := Nat.div_le_self (u + k) d
  have rounding := Nat.lt_mul_div_succ u hd
  have batch : stretch (2 * d) u = 2 ^ (u + u / d / 2) := by rw [stretch, Nat.div_div_eq_div_mul, mul_comm]
  have all : stretch d (u + k) = 2 ^ (u + k + (u + k) / d) := rfl
  rw [← Nat.div_div_eq_div_mul] at small smaller
  rw [mul_comm 8, ← Nat.div_div_eq_div_mul u]
  generalize (u + k) / (20 * d * (k + 1)) = w at *
  generalize (u + k) / d = y' at *
  generalize u / d = y at *
  rw [mul_add_one] at share
  have pos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
  have failure : 2 ^ w + c * u + 4 ≤ (c * u + 5) * 2 ^ w := by nlinarith [Nat.mul_le_mul_left (c * u) pos]
  have checks : C * (2 ^ w + c * u + 4) ≤ 2 ^ (y / 40 + w) :=
    calc _ ≤ C * (c * u + 5) * 2 ^ w := by rw [mul_assoc]; gcongr
      _ ≤ _ := by rw [pow_add]; gcongr
  refine ⟨by omega, many.trans Nat.lt_two_pow_self.le, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left C (by omega)).trans (checks.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · nlinarith [Nat.mul_le_mul_left d (show y + 1 ≤ 16 * (y / 8) by omega)]
  have finding : samplesUsed k w (y / 8) (2 ^ w + c * u + 4) (2 ^ (u + y / 2)) ≤ 2 ^ (u + k + y' - 1) :=
    calc _ ≤ samplesUsed k w (y / 8) ((c * u + 5) * 2 ^ w) (2 ^ (u + y / 2)) := by unfold samplesUsed; gcongr
      _ = K * (c * u + 5) ^ 2 * 2 ^ (w * k + 2 * w + 2 * (y / 8) + (u + y / 2)) := by
          rw [samplesUsed, hK]; generalize c * u + 5 = a; ring
      _ ≤ 2 ^ (y / 40) * 2 ^ (w * k + 2 * w + 2 * (y / 8) + (u + y / 2)) := Nat.mul_le_mul_right _ small
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have checking : C * 2 ^ (u + k) * (c * u + 2 ^ w) ≤ 2 ^ (u + k + y' - 1) :=
    calc _ = C * (c * u + 2 ^ w) * 2 ^ (u + k) := mul_right_comm ..
      _ ≤ 2 ^ (y / 40 + w) * 2 ^ (u + k) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left C (by omega)).trans checks)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  rw [batch, all]
  exact (Nat.add_le_add finding checking).trans_eq (by rw [← mul_two, ← pow_succ]; congr 1; omega)

end NoisyXor.Parities
