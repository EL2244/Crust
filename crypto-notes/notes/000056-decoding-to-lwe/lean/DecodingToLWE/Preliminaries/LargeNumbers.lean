import DecodingToLWE.Preliminaries.PolynomialBounds

/-! # Inequalities for all large sizes

Inside the proof all sizes are natural numbers, and `n ≤ z ^ E` stands for z ≥ n ^ (1 / E). -/

namespace DecodingToLWE
open Filter

/-! ## Small probabilities -/

theorem mul_inv_le_inv {F L L' : ℕ} (pos : 0 < L') (h : F * L' ≤ L) : (F : ℝ) * (L : ℝ)⁻¹ ≤ (L' : ℝ)⁻¹ := by
  rcases L.eq_zero_or_pos with rfl | large
  · simp
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by exact_mod_cast large) (by exact_mod_cast pos), one_mul]
  exact_mod_cast h

theorem inv_le_inv_nat {L L' : ℕ} (pos : 0 < L') (h : L' ≤ L) : (L : ℝ)⁻¹ ≤ (L' : ℝ)⁻¹ := by gcongr

theorem one_div_nat_le {S T : ℕ} (pos : 0 < S) (le : S ≤ T) : (1 / T : ℝ) ≤ 1 / S := by gcongr

theorem mul_one_div_nat_le {F S T : ℕ} (pos : 0 < S) (le : F * S ≤ T) : F * (1 / T : ℝ) ≤ 1 / S := by
  simpa only [one_div] using mul_inv_le_inv pos le

theorem mul_half_pow_le {F L z : ℕ} (pos : 0 < L) (h : F * L ≤ 2 ^ z) : (F : ℝ) * 2⁻¹ ^ z ≤ (L : ℝ)⁻¹ := by
  simpa only [inv_pow, Nat.cast_pow, Nat.cast_ofNat] using mul_inv_le_inv pos h

/-! ## Rates of growth -/

namespace Large

theorem const_mul_pow (C a : ℕ) : ∀ᶠ n : ℕ in atTop, C * n ^ a ≤ n ^ (a + 1) :=
  (eventually_ge_atTop C).mono fun _ h => (Nat.mul_le_mul_right _ h).trans Nat.pow_succ'.ge

/-- An exponential outgrows every polynomial. -/
theorem pow_le_two_pow (C k : ℕ) : ∀ᶠ z : ℕ in atTop, C * z ^ k ≤ 2 ^ z := by
  filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k one_lt_two).const_mul_left (C : ℝ)).eventuallyLE] with z h
  exact_mod_cast (by simpa using h : (C * z ^ k : ℝ) ≤ 2 ^ z)

variable {p : ℕ → Prop}

/-- What holds for all large numbers holds for the logarithm of a large number. -/
theorem lg (h : ∀ᶠ l in atTop, p l) : ∀ᶠ n in atTop, p (Nat.log 2 n) :=
  let ⟨l, k⟩ := eventually_atTop.1 h; eventually_atTop.2 ⟨2 ^ l, fun _ e => k _ (Nat.le_log_of_pow_le one_lt_two e)⟩

/-- It also holds for everything above its `E`-th root. -/
theorem root (E : ℕ) (h : ∀ᶠ z in atTop, p z) : ∀ᶠ n in atTop, ∀ z, n ≤ z ^ E → p z :=
  let ⟨l, k⟩ := eventually_atTop.1 h
  eventually_atTop.2 ⟨l ^ E + 1, fun _ e z f => k _ (le_of_not_gt fun g => by have := Nat.pow_le_pow_left g.le E; omega)⟩

theorem succ_pow (E : ℕ) : ∀ᶠ z : ℕ in atTop, (z + 1) ^ E ≤ z ^ (E + 1) := by
  filter_upwards [const_mul_pow (2 ^ E) E, eventually_ge_atTop 1] with z h o
  exact ((Nat.pow_le_pow_left (show z + 1 ≤ 2 * z by omega) E).trans (mul_pow ..).le).trans h

/-- Every large `n` lies between `z ^ E` and `z ^ (E + 1)` for a large `z`. So all parameters can be chosen as powers of
`z`. -/
theorem base {E : ℕ} (e : 0 < E) (h : ∀ᶠ z in atTop, p z) :
    ∀ᶠ n in atTop, ∃ z, p z ∧ z ^ E ≤ n ∧ n < (z + 1) ^ E ∧ n < z ^ (E + 1) := by
  obtain ⟨l, k⟩ := eventually_atTop.1 (h.and (succ_pow E))
  filter_upwards [root E (eventually_ge_atTop (l + 1))] with n r
  have above := Nat.lt_pow_nthRoot_add_one e.ne' n
  have := k (E.nthRoot n) (by have := r _ above.le; omega)
  exact ⟨_, this.1, Nat.pow_nthRoot_le (.inl e.ne'), above, above.trans_le this.2⟩

theorem lg_pow_le (C k : ℕ) : ∀ᶠ n : ℕ in atTop, C * Nat.log 2 n ^ k ≤ n := by
  filter_upwards [lg (pow_le_two_pow C k), eventually_ge_atTop 1] with n h o
  exact h.trans (Nat.pow_log_le_self 2 (by omega))

end Large
end DecodingToLWE
