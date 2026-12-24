import BlockCiphers.SumsOfProducts.NumberOnTheForehead.LoweringManyDegrees

/-! Geometric decay is stated in natural numbers. Each lowering multiplies a degree of at least `L` by at most `1 -
1 / (4 L)`, so `4 L r` lowerings lead from `2 ^ r F` down to `F`, for any `F ≥ L` (`iterate_lower_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {k r q L D F : ℕ}

/-- The inequality `(1 - 1 / k) ^ k ≤ 1 / 2`, with denominators cleared. -/
theorem two_mul_sub_one_pow_le (hk : 1 ≤ k) : 2 * (k - 1) ^ k ≤ k ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have := pow_add_mul_le_add_pow (a := k) (b := 1) k.zero_le (Nat.zero_le _) (k + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_id, mul_one, pow_succ] at this ⊢
  nlinarith [Nat.zero_le (k ^ k)]

/-- If `k r ≤ q`, then `(1 - 1 / k) ^ q ≤ 1 / 2 ^ r`. -/
theorem two_pow_mul_sub_one_pow_le (hk : 1 ≤ k) (h : k * r ≤ q) : 2 ^ r * (k - 1) ^ q ≤ k ^ q := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  calc _ = (2 * (k - 1) ^ k) ^ r * (k - 1) ^ s := by rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ (k ^ k) ^ r * k ^ s := by
        have := two_mul_sub_one_pow_le hk
        gcongr
        exact Nat.sub_le ..
    _ = _ := by rw [pow_add, pow_mul]

theorem lower_le_self (L D : ℕ) : lower L D ≤ D := by
  have := Nat.div_le_self D L
  rw [lower]
  generalize D / L = d at *
  omega

theorem mul_lower_le (hL : 1 ≤ L) (h : L ≤ D) : 4 * L * lower L D ≤ (4 * L - 1) * D := by
  have one : 1 ≤ D / L := Nat.div_pos h hL
  have le : D / L ≤ D := Nat.div_le_self ..
  obtain ⟨x, hx, sum⟩ : ∃ x, D / L + 1 ≤ 4 * x ∧ lower L D + x = D := ⟨D / L - D / L / 2, by omega, by
    rw [lower]; omega⟩
  have : D ≤ 4 * L * x := (Nat.lt_mul_div_succ D hL).le.trans (by nlinarith)
  have : 4 * L * lower L D + 4 * L * x = 4 * L * D := by rw [← mul_add, sum]
  rw [Nat.sub_one_mul]
  omega

/-- As long as the degree is above `F`, each lowering gains a factor of `1 - 1 / (4 L)`. -/
theorem iterate_lower_le_or (hL : 1 ≤ L) (hF : L ≤ F) (D₀ n : ℕ) :
    (fun D => max (lower L D) F)^[n] D₀ ≤ F ∨
      (4 * L) ^ n * (fun D => max (lower L D) F)^[n] D₀ ≤ (4 * L - 1) ^ n * D₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (fun D => max (lower L D) F)^[n] D₀ = D at ih
    refine (le_or_gt (lower L D) F).imp (fun h => max_le h le_rfl) fun h => ?_
    have lt : F < D := h.trans_le (lower_le_self L D)
    calc _ = (4 * L) ^ n * (4 * L * lower L D) := by rw [max_eq_left h.le, pow_succ, mul_assoc]
      _ ≤ (4 * L) ^ n * ((4 * L - 1) * D) := Nat.mul_le_mul_left _ (mul_lower_le hL (hF.trans lt.le))
      _ = (4 * L - 1) * ((4 * L) ^ n * D) := mul_left_comm ..
      _ ≤ (4 * L - 1) * ((4 * L - 1) ^ n * D₀) := Nat.mul_le_mul_left _ (ih.resolve_left lt.not_ge)
      _ = _ := by rw [pow_succ', mul_assoc]

/-- Starting at `2 ^ r F`, `4 L r` lowerings suffice to reach `F`. -/
theorem iterate_lower_le (hL : 1 ≤ L) (hF : L ≤ F) (hq : 4 * L * r ≤ q) :
    (fun D => max (lower L D) F)^[q] (2 ^ r * F) ≤ F := by
  refine (iterate_lower_le_or hL hF _ q).elim id fun h => Nat.le_of_mul_le_mul_left (h.trans ?_) (by positivity)
  rw [← mul_assoc, mul_comm _ (2 ^ r)]
  exact Nat.mul_le_mul_right _ (two_pow_mul_sub_one_pow_le (by omega) hq)

end Pke.Keys.Forehead
