import Mathlib

/-! # The degree, the field and the dimension (Section 8.2)

The degree `r` is about `√(log T)`, as in the paper. The size of the field is a prime of about `r ^ 5`, where the paper has a
power of two of about `r ^ 6`. -/

namespace WorstCaseLpn.Votes
open Filter

variable {r ℓ Q T : ℕ}

/-- The degree is so small that `r ^ r ≤ T`, and so large that `log T` is at most about `r ^ 2`. -/
theorem exists_degree (D : ℕ) : ∀ᶠ T : ℕ in atTop, ∃ r ≥ D, r ^ r ≤ T ∧ Real.log T ≤ ((r + 1) ^ 2 : ℕ) := by
  filter_upwards [eventually_ge_atTop (2 ^ D ^ 2)] with T large
  have pos : 0 < T := (Nat.two_pow_pos _).trans_le large
  obtain ⟨r, lower, upper⟩ : ∃ r, 2 ^ r ^ 2 ≤ T ∧ T < 2 ^ (r + 1) ^ 2 :=
    ⟨(Nat.log 2 T).sqrt, (Nat.pow_le_pow_right two_pos (Nat.sqrt_le' _)).trans (Nat.pow_log_le_self 2 pos.ne'),
      (Nat.lt_pow_succ_log_self one_lt_two T).trans_le (Nat.pow_le_pow_right two_pos (Nat.lt_succ_sqrt' _))⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · have squares := (Nat.pow_lt_pow_iff_right one_lt_two).1 (large.trans_lt upper)
    exact Nat.le_of_lt_succ (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) squares)
  · rw [sq, pow_mul] at lower
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r).trans lower
  · calc Real.log T ≤ Real.log (2 ^ (r + 1) ^ 2) := Real.log_le_log (Nat.cast_pos.2 pos) (by exact_mod_cast upper.le)
      _ ≤ _ := by
        rw [Real.log_pow]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_le_sub_one_of_pos two_pos])

/-- A field of about `r ^ 5` elements has far more than `r ^ 2 * log T` of them. -/
theorem exists_field {D : ℕ} (large : 4 * D + 2 ≤ r) (log : Real.log T ≤ ((r + 1) ^ 2 : ℕ)) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K),
      r ≤ Fintype.card K ∧ Fintype.card K ≤ r ^ 6 ∧ D * r ^ 2 * Real.log T ≤ Fintype.card K := by
  obtain ⟨Q, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (r ^ 5) (pow_ne_zero 5 (by omega))
  have : Fact Q.Prime := ⟨prime⟩
  have many : D * r ^ 2 * (r + 1) ^ 2 ≤ Q :=
    calc D * r ^ 2 * (r + 1) ^ 2 ≤ D * r ^ 2 * (2 * r) ^ 2 := by gcongr; omega
      _ = 4 * D * r ^ 4 := by ring
      _ ≤ r * r ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ Q := pow_succ' r 4 ▸ lower.le
  refine ⟨ZMod Q, inferInstance, inferInstance, ?_⟩
  rw [ZMod.card]
  exact ⟨(Nat.le_self_pow (by omega) r).trans lower.le, upper.trans (pow_succ' r 5 ▸ Nat.mul_le_mul_right _ (by omega)),
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by exact_mod_cast many)⟩

/-- There are few polynomials on a line, and a grid with room for `T ^ a` positions lies in a space of polynomial size. -/
theorem exists_dimension (two : 2 ≤ r) (small : r ^ r ≤ T) (field : Q ≤ r ^ 6) (a : ℕ) :
    ∃ ℓ > 0, T ^ a ≤ r ^ ℓ ∧ ℓ * Q ^ (ℓ + 2 * r - 1) ≤ T ^ (7 * a + 19) := by
  have short : r ≤ T := (Nat.le_self_pow (by omega) r).trans small
  refine ⟨Nat.log r (T ^ a) + 1, Nat.succ_pos _, (Nat.lt_pow_succ_log_self two _).le, ?_⟩
  have grid : r ^ (Nat.log r (T ^ a) + 1) ≤ T ^ (a + 1) :=
    Nat.mul_le_mul (Nat.pow_log_le_self r (pow_ne_zero a (by omega))) short
  generalize Nat.log r (T ^ a) + 1 = ℓ at grid ⊢
  calc ℓ * Q ^ (ℓ + 2 * r - 1) ≤ r ^ ℓ * (r ^ 6) ^ (ℓ + 2 * r) :=
        Nat.mul_le_mul (Nat.lt_pow_self two).le
          ((Nat.pow_le_pow_left field _).trans (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)))
    _ = (r ^ ℓ) ^ 7 * (r ^ r) ^ 12 := by ring
    _ ≤ (T ^ (a + 1)) ^ 7 * T ^ 12 := Nat.mul_le_mul (Nat.pow_le_pow_left grid 7) (Nat.pow_le_pow_left small 12)
    _ = T ^ (7 * a + 19) := by ring

/-- There are no more input wires than votes in one step. -/
theorem card_inputs_le (K : Type) [Fintype K] [Nonempty K] (degree : 0 < r) (dimension : 0 < ℓ) :
    Fintype.card ((Fin ℓ → K) × K) ≤ ℓ * Fintype.card K ^ (ℓ + 2 * r - 1) :=
  calc Fintype.card ((Fin ℓ → K) × K) = Fintype.card K ^ (ℓ + 1) := by simp [pow_succ]
    _ ≤ Fintype.card K ^ (ℓ + 2 * r - 1) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ dimension

end WorstCaseLpn.Votes
