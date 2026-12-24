import AffineExtractors.Pattern.GoodSlice

/-!
# Step 5: every other rotation vanishes twice over

A rotation whose main switches lie in the arc has two of them off, because the differences of 0, 1 and 3 are distinct.
Any other rotation has two whole blocks in the wide gap.
-/

namespace AffineExtractors.IsGoodSlice

variable {𝕃 : Type} [Field 𝕃] {n T R g s j : ℕ} {main K : Finset ℕ} {y : ℕ → MvPolynomial (Coordinate g) 𝕃}
  (h : IsGoodSlice n T R g s main K y)
include h

/-- Two neighboring blocks of a long rotation lie in the wide gap. -/
theorem blocks_in_gap (low : 2 * g ≤ j) (high : j < (R + 5) * g) :
    ∃ b, b + 1 < R ∧ ∀ i, (5 + b) * g ≤ i → i < (7 + b) * g → y (j + i) = 0 := by
  have pos : 0 < g := Nat.pos_of_mul_pos_left (j.zero_le.trans_lt high)
  have := (Nat.le_div_iff_mul_le pos).2 low
  have := (Nat.div_lt_iff_lt_mul pos).2 high
  have := h.two_le_degree
  refine ⟨R - j / g, by omega, fun i le lt => h.gap _ ?_ ?_⟩
  · linarith [Nat.mul_le_mul_right g (by omega : R ≤ j / g + (R - j / g)), Nat.div_mul_le_self j g]
  · linarith [Nat.mul_le_mul_right g (by omega : j / g + (R - j / g) ≤ R + 4), Nat.lt_mul_div_succ j pos, h.gap_ge]

theorem vanishes (hmain : ∀ a ∈ main, a = 0 ∨ a = 1 ∨ a = 3) (lt : j < n) (other : ∀ u < s, j ≠ spacing T R * u) :
    VanishesTwice R g fun i => y (j + i) := by
  have := h.spacing_le
  have := h.lt_spacing
  have on {l} (lt : l < 4 * g) (ne : y l ≠ 0) : ∃ u < s, ∃ a, (a = 0 ∨ a = 1 ∨ a = 3) ∧ l = spacing T R * u + a := by
    obtain ⟨u, hu, a, ha, eq⟩ := by_contra fun off => ne ((h.main_switch l lt).trans (ite_eq_right off))
    exact ⟨u, hu, a, hmain a ha, eq⟩
  obtain short | long | backward : j + 3 < 4 * g ∨ (2 * g ≤ j ∧ j < (R + 5) * g) ∨ (R + 5) * g ≤ j := by omega
  · -- If two main switches are on, they belong to one survivor, and their distance shows which they are.
    have one_off (a b) (pair : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 3 ∨ a = 1 ∧ b = 3) : y (j + a) = 0 ∨ y (j + b) = 0 := by
      by_contra! both
      obtain ⟨u, hu, a', ha', eq⟩ := on (by omega) both.1
      obtain ⟨v, -, b', hb', eq'⟩ := on (by omega) both.2
      obtain rfl := h.same_survivor (u := u) (v := v) (a := a' + b) (b := b' + a) (by omega) (by omega) (by omega)
      exact other u hu (by omega)
    have := one_off 0 1 (by simp)
    have := one_off 0 3 (by simp)
    have := one_off 1 3 (by simp)
    unfold VanishesTwice
    tauto
  · exact .inr (.inr (.inr (h.blocks_in_gap long.1 long.2)))
  · -- The first main switch is in the gap. So is the second, unless the third is at position 2.
    obtain inside | last := (Nat.succ_le_of_lt lt).lt_or_eq
    · exact .inl ⟨h.gap j backward lt, h.gap _ (by omega) inside⟩
    refine .inr (.inl ⟨h.gap j backward lt, ?_⟩)
    change y (j + 3) = 0
    rw [show j + 3 = n + 2 by omega, h.periodic]
    by_contra ne
    obtain ⟨u, -, a, ha, eq⟩ := on (by omega) ne
    obtain rfl := h.same_survivor (u := u) (v := 0) (a := a) (b := 2) (by omega) (by omega) (by omega)
    omega

end AffineExtractors.IsGoodSlice
