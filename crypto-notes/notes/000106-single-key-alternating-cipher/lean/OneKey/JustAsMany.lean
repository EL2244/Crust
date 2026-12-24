import OneKey.Advantage.Main
import OneKey.Rotation
import OneKey.Known.GenericAttack
import OneKey.Known.IndependentKeys

/-!
# Just as many queries

By Theorems 1.1 and 1.3, a constant advantage against one key takes `N ^ (r / (r + 1)) / poly(n)` queries. With a polynomial
factor more, the generic attack breaks independent keys too. The converse follows in the same way from the bound for
independent keys.
-/

namespace OneKey

theorem matchesIndependentKeys_of_le {r d : ℕ} {adv : ℕ → ℕ → ℝ} (hr : 1 ≤ r) (B : ℝ)
    (secure : ∀ n q : ℕ, r < n → 1 ≤ q → adv n q ≤ B * n ^ d * q ^ ((r + 1) / r : ℝ) / 2 ^ n) :
    MatchesIndependentKeys r adv := fun ε pos => by
  obtain ⟨A, attack⟩ := exponent_is_optimal r hr
  refine ⟨⌈A⌉₊ + ⌈B / ε⌉₊ + r + d + 2, fun n q large hq wins => ?_⟩
  have hA : A ≤ n := Nat.ceil_le.1 (by omega)
  have hB : B ≤ n * ε := (div_le_iff₀ pos).1 (Nat.ceil_le.1 (by omega))
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
  have r0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have many : (2 ^ n : ℝ) ≤ n ^ (d + 1) * q ^ ((r + 1) / r : ℝ) := by
    refine le_of_mul_le_mul_left (((le_div_iff₀ (by positivity)).1 (wins.trans (secure n q (by omega) hq))).trans ?_) pos
    calc _ ≤ n * ε * n ^ d * q ^ ((r + 1) / r : ℝ) := by gcongr
      _ = _ := by ring
  refine (attack n _ _ hA ?_).1
  calc A * (2 ^ n : ℝ) ^ (r / (r + 1) : ℝ) ≤ n * (n ^ (d + 1) * q ^ ((r + 1) / r : ℝ) : ℝ) ^ (r / (r + 1) : ℝ) := by gcongr
    _ = n * ((n ^ (d + 1) : ℝ) ^ (r / (r + 1) : ℝ) * q) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul q.cast_nonneg,
        show ((r + 1) / r * (r / (r + 1)) : ℝ) = 1 by field_simp, Real.rpow_one]
    _ ≤ n * (n ^ (d + 1) * q) := by
      gcongr n * (?_ * q)
      exact Real.rpow_le_self_of_one_le (one_le_pow₀ n1) ((div_le_one (by linarith)).2 (by linarith))
    _ = (n ^ (d + 2) * q : ℕ) := by push_cast; ring
    _ ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by omega) (by omega)))

theorem just_as_many_queries : JustAsManyQueries :=
  ⟨fun r hr => matchesIndependentKeys_of_le (d := 3 * r) hr ((256 * r) ^ (3 * r)) fun n q _ hq =>
      (repeated_key_is_secure n r q (by omega) hr hq).trans_eq (by rw [mul_pow]),
    fun r hr => (rotated_key_is_secure r hr).elim (matchesIndependentKeys_of_le (by omega))⟩

/-- Conversely, no key schedule needs more queries than independent keys do, up to a constant factor. -/
theorem no_more_queries {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℕ, ∀ (n q : ℕ) (keys : Law (Fin (r + 1) → Block n)), C ≤ n → ε ≤ Adv (independentKeys n r) keyAlternating q q →
      1 / 2 ≤ Adv keys keyAlternating (C * q) (C * q) ∧ 1 / 2 ≤ Adv keys onePermutation (C * q) (C * q) := by
  obtain ⟨A, attack⟩ := exponent_is_optimal r hr
  obtain ⟨B, hB⟩ := exists_nat_gt (4 ^ r / ε)
  have B1 : 0 < B := Nat.cast_pos.1 (lt_trans (by positivity) hB)
  refine ⟨⌈A⌉₊ * B, fun n q keys large wins =>
    attack n _ keys (Nat.ceil_le.1 ((Nat.le_mul_of_pos_right _ B1).trans large)) ?_⟩
  have secure := wins.trans (independent_keys_are_secure n r q q)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← le_div_iff₀' pos] at secure
  have many : (2 ^ n : ℝ) ^ (r / (r + 1) : ℝ) ≤ B * q := by
    refine le_of_pow_le_pow_left₀ r.succ_ne_zero (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_succ, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
    calc _ ≤ 4 ^ r / ε * q ^ (r + 1) := secure.trans_eq (by ring)
      _ ≤ B ^ (r + 1) * q ^ (r + 1) := by gcongr; exact hB.le.trans (le_self_pow₀ (Nat.one_le_cast.2 B1) r.succ_ne_zero)
      _ = _ := (mul_pow _ _ _).symm
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul (Nat.le_ceil A) many (by positivity) (Nat.cast_nonneg _)

end OneKey
