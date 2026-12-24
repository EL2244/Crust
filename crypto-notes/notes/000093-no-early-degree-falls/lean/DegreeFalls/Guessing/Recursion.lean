import DegreeFalls.SecondExample.Condition

/-!
# A closed bound for the recursion (10.1)

If the number `h` in the recursion could be a fraction, then `μⱼ(c, i, u)` would be proportional to `c`. Rounding costs
at most one of the `c` variables for each of the `i` degrees. With the slopes `χ(u) = Au / (u + A + 1)` of the proof of
Proposition 11.2, this gives a simple form of the sufficient condition.
-/

namespace DegreeFalls

variable {d q j c i u L : ℕ} {marks : ℕ → ℕ}

/-- More variables and fewer forms do no harm. -/
theorem Fits.mono (fits : Fits d q marks j c i u L) {c' u' L' : ℕ} (hc : c ≤ c') (hu : u ≤ u') (hL : L' ≤ L) :
    Fits d q marks j c' i u' L' := by
  induction fits generalizing c' u' L' with
  | no_block => exact .no_block
  | no_degree => exact .no_degree
  | new_block _ ih => exact Nat.le_zero.1 hL ▸ .new_block (ih le_rfl hu le_rfl)
  | new_variable h _ _ _ _ same lower =>
    obtain ⟨u', rfl⟩ : ∃ v, u' = v + 1 := ⟨u' - 1, by omega⟩
    exact .new_variable h (by omega) (by omega) (same hc (by omega) (by omega)) (lower (by omega) (by omega) hL)

/-- No form fits until there are unmarked variables. -/
theorem Fits.marks_le (fits : Fits d q marks (j + 1) c (i + 1) u L) (pos : 0 < L) : marks (i + 1) ≤ u := by
  cases fits <;> omega

/-- The bound `μⱼ(c, i, u) ≥ (c - i) χ` for all `c`, without marks. -/
def HasSlope (d q j i u : ℕ) (χ : ℚ) : Prop := ∀ c L : ℕ, L ≤ (c - i : ℕ) * χ → Fits d q (fun _ => 0) j c i u L

/-- One more variable raises the slope from `χ` to `χ'`, if the slope `below` of the degree beneath is large enough. -/
theorem HasSlope.succ {χ χ' below : ℚ} (same : HasSlope d q j (i + 1) u χ) (lower : HasSlope d q j i u below)
    (nonneg : 0 ≤ χ) (le : χ ≤ χ') (le_add_one : χ' ≤ χ + 1) (below_nonneg : 0 ≤ below)
    (step : χ' ≤ (1 - (χ' - χ)) * below) : HasSlope d q j (i + 1) (u + 1) χ' := by
  intro c L hL
  rcases Nat.lt_or_ge c (i + 1) with small | large
  · exact (same c L (by simpa [Nat.sub_eq_zero_of_le small.le] using hL)).mono le_rfl u.le_succ le_rfl
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' large
  rw [Nat.add_sub_cancel] at hL
  have t_nonneg : (0 : ℚ) ≤ t := t.cast_nonneg
  obtain ⟨h, h_le, rounded_up, by_less_than_one⟩ : ∃ h ≤ t, t * (χ' - χ) ≤ h ∧ h < t * (χ' - χ) + 1 :=
    ⟨⌈t * (χ' - χ)⌉₊, Nat.ceil_le.2 (mul_le_of_le_one_right t_nonneg (by linarith)), Nat.le_ceil _,
      Nat.ceil_lt_add_one (mul_nonneg t_nonneg (by linarith))⟩
  refine .new_variable h u.zero_le (by omega) (same _ _ ?_) (lower _ _ ?_)
  · rw [Nat.add_sub_cancel]
    rcases le_total L h with few | many
    · simpa [Nat.sub_eq_zero_of_le few] using mul_nonneg t_nonneg nonneg
    · rw [Nat.cast_sub many]
      linarith
  · rw [show t + (i + 1) - h - i = t - h + 1 by omega, Nat.cast_add_one, Nat.cast_sub h_le]
    calc (L : ℚ) ≤ t * ((1 - (χ' - χ)) * below) := hL.trans (mul_le_mul_of_nonneg_left step t_nonneg)
      _ ≤ (t - h + 1) * below := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) below_nonneg

/-- The slope `χ(u)`, reached `u` variables after a degree has begun. -/
def slopeAfter (A u : ℕ) : ℚ := A * u / (u + A + 1)

theorem slopeAfter_nonneg (A u : ℕ) : 0 ≤ slopeAfter A u := by
  unfold slopeAfter
  positivity

theorem slopeAfter_succ_sub (A u : ℕ) :
    slopeAfter A (u + 1) - slopeAfter A u = A * (A + 1) / ((u + A + 1) * (u + 1 + A + 1)) := by
  simp only [slopeAfter, Nat.cast_add_one]
  field_simp
  ring

theorem HasSlope.slopeAfter_succ {A n : ℕ} (same : HasSlope d q j (i + 1) n (slopeAfter A u))
    (lower : HasSlope d q j i n (slopeAfter A (u + A + 1))) :
    HasSlope d q j (i + 1) (n + 1) (slopeAfter A (u + 1)) := by
  have u_nonneg : (0 : ℚ) ≤ u := u.cast_nonneg
  refine same.succ lower (slopeAfter_nonneg A u) ?_ ?_ (slopeAfter_nonneg A _) (le_of_eq ?_)
  · rw [← sub_nonneg, slopeAfter_succ_sub]
    positivity
  · rw [← sub_le_iff_le_add', slopeAfter_succ_sub, div_le_one (by positivity)]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · simp only [slopeAfter, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Each block and each degree delays the slopes by `A + 1` variables, after which they have reached `A / 2`. -/
theorem fits_of_le {A a b : ℕ} (short : 2 * (q + Nat.log 2 a) ≤ (d - b) * A) :
    Fits d q (fun _ => 0) a d b ((A + 1) * (a + b)) (q + Nat.log 2 a) := by
  induction a generalizing b with
  | zero => exact .no_block
  | succ a previous =>
    have slopes : ∀ i ≤ b, ∀ u, HasSlope d q (a + 1) i ((A + 1) * (a + i) + u) (slopeAfter A u) := by
      intro i hi
      induction i with
      | zero => exact fun _ _ _ _ => .no_degree
      | succ i lower =>
        intro u
        induction u with
        | zero =>
          intro c L hL
          obtain rfl : L = 0 := by simpa [slopeAfter] using hL
          have : Nat.log 2 a ≤ Nat.log 2 (a + 1) := Nat.log_mono_right a.le_succ
          have : (d - b) * A ≤ (d - (i + 1)) * A := Nat.mul_le_mul_right A (by omega)
          exact .new_block (previous (by omega))
        | succ u same =>
          refine same.slopeAfter_succ ?_
          convert lower (by omega) (u + A + 1) using 1
          ring
    refine (slopes b le_rfl (A + 1) d _ ?_).mono le_rfl (le_of_eq (by ring)) le_rfl
    have half : slopeAfter A (A + 1) = A / 2 := by
      simp only [slopeAfter, Nat.cast_add_one]
      field_simp
      ring
    rw [half, ← mul_div_assoc, le_div_iff₀' two_pos]
    exact_mod_cast short

/-- A form of the condition (10.2) without marks and without the recursion. -/
theorem sufficient_of_le {M' m n a b : ℕ} (d p q A : ℕ) (forms : M' ≤ p * q) (hm : (p + a - 1) * d ≤ m)
    (hn : (A + 1) * (a + b) ≤ n) (short : 2 * (q + a) ≤ (d - b) * A) : Sufficient M' m m n n a a b b := by
  have := Nat.log_le_self 2 a
  refine ⟨d, p, q, forms, hm, hm, ?_⟩
  simpa using (fits_of_le (d := d) (q := q) (A := A) (a := a) (b := b) (by omega)).mono le_rfl hn le_rfl

end DegreeFalls
