import RandomLinearCodes.Statements
import RandomLinearCodes.LowerBounds.Center

/-!
# The generalized Singleton bound (1.1)

By the pigeonhole principle, a code of rate `R` has `L + 1` codewords that are equal in almost `R n` positions. Share out the
other positions among them. The word that copies each codeword on its share is close to them all.
-/

open Finset Filter Real

namespace RandomLinearCodes

/-- If the code has `(L + 1) qᵗ` words, and the positions have room for `t` common ones and `L + 1` shares of size `b`, then
some word agrees with `L + 1` codewords in `t + b` positions each. This limits the radius. -/
theorem ShortLists.radius_lt {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] {n r L t b : ℕ} {C : Finset (Fin n → A)}
    (short : ShortLists C r L) (room : t + (L + 1) * b ≤ n) (large : (L + 1) * Fintype.card A ^ t ≤ #C) : r + (t + b) < n := by
  obtain ⟨y, -, T, hT, size, agree⟩ := exists_center (J := univ) (Classical.arbitrary _) (room.trans (card_fin n).ge) large
  by_contra! h
  have ball : T ⊆ {c ∈ C | hammingDist y c ≤ r} := fun c hc =>
    mem_filter.2 ⟨hT hc, by linarith [agree c hc, agreement_add_hammingDist univ y c]⟩
  simpa [size] using (card_le_card ball).trans (short y)

theorem generalized_singleton : GeneralizedSingleton := by
  intro n q L R δ hR hL code
  obtain ⟨hn, two⟩ := code.nontrivial hR
  obtain ⟨A, _, _, C, rfl, size, decodable⟩ := code.exists_finset hR
  -- Take `t = ⌊R n⌋ - L` common positions.
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_floor hL)
  have size : Fintype.card A ^ (L + t) ≤ #C := pow_le_of_rpow_le two size (ht ▸ Nat.floor_le (by positivity))
  have fits : L + t ≤ n := (Nat.pow_le_pow_iff_right two).1 (size.trans (by simpa using card_le_univ C))
  have large : (L + 1) * Fintype.card A ^ t ≤ #C :=
    (Nat.mul_le_mul_right _ (Nat.lt_pow_self two)).trans (Nat.pow_add _ L t ▸ size)
  -- The others make `L + 1` shares of size `b`, with at most `L` left over.
  obtain ⟨b, room, left_over⟩ : ∃ b, t + (L + 1) * b ≤ n ∧ n ≤ t + (L + 1) * b + L :=
    ⟨(n - t) / (L + 1), by have := Nat.div_add_mod (n - t) (L + 1); have := Nat.mod_lt (n - t) L.add_one_pos; omega⟩
  have radius : δ * n < n - (t + b) := by
    have : Nonempty A := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨r, hr⟩ : ∃ r, n = r + (t + b) := Nat.exists_eq_add_of_le' (by linarith [(L * b).zero_le])
    by_contra! h
    exact ((decodable r (le_trans (by simp [hr]) h)).radius_lt room large).ne' hr
  have rounding := Nat.lt_floor_add_one (R * n)
  rw [ht, Nat.cast_add] at rounding
  have left_over : (n : ℝ) ≤ t + (L + 1) * b + L := by exact_mod_cast left_over
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have L_pos : (0 : ℝ) < L + 1 := by positivity
  rw [div_mul_eq_mul_div, div_add_div _ _ L_pos.ne' n_pos.ne', lt_div_iff₀ (mul_pos L_pos n_pos)]
  linarith [mul_lt_mul_of_pos_left radius L_pos, mul_le_mul_of_nonneg_left rounding.le L.cast_nonneg]

/-- For a fixed radius and long codes, the error term disappears. -/
theorem eventually_radius_le {R : ℝ} (hR : 0 < R) (δ : ℝ) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q, CodeExists n q R δ L → δ * (L + 1) ≤ L * (1 - R) := by
  simp only [← le_div_iff₀ (show (0 : ℝ) < L + 1 by positivity), ← div_mul_eq_mul_div]
  obtain le | gt := le_or_gt δ (L / (L + 1) * (1 - R))
  · exact .of_forall fun _ _ _ => le
  have long (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [long (L / R), long ((L + 1) / (δ - L / (L + 1) * (1 - R)))] with n h₁ h₂ q code
  have := generalized_singleton n q L R δ hR ((div_le_iff₀' hR).1 h₁) code
  rw [div_le_iff₀' (sub_pos.2 gt), ← div_le_iff₀ (Nat.cast_pos.2 (code.nontrivial hR).1)] at h₂
  linarith

end RandomLinearCodes
