import DegreeFalls.Thresholds.Budgets

/-!
# Below the threshold (Section 7.1)

Parts (a) of Theorems 1.1 and 1.2. The margin `ε` leaves room for `εM / 2` spare forms in the examples. These parts need
only that `M` is large compared with the number of variables. The constants are explicit, but no effort is made to keep
them small.
-/

namespace DegreeFalls
open Finset

variable {M m n D : ℕ} {ε : ℝ}

/-- About `εM / 2` spare forms use up three quarters of the margin, and pay for a factor `2ᵗ` in the failure
probability. -/
private theorem exists_spare (pos : 0 < ε) {t : ℕ} (ht : 0 < t) (large : 4 * t ≤ ε * M) :
    ∃ s : ℕ, (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * M ≤ (1 - ε) * y → x * (M + s : ℕ) ≤ (1 - ε / 4) * y) ∧
      ∀ ρ : ℕ, ρ ≤ 2 ^ t → (ρ / 2 ^ s : ℝ) ≤ 2 ^ (-(ε * M / 4)) := by
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨s, le, lt⟩ : ∃ s : ℕ, ε * M / 2 ≤ s ∧ s < ε * M / 2 + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  refine ⟨s, fun x y hx hy margin => ?_, fun ρ hρ => ?_⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_left (by linarith : (s : ℝ) ≤ 3 / 4 * ε * M) hx,
      mul_le_mul_of_nonneg_left margin pos.le, (by positivity : 0 ≤ ε ^ 2 * y)]
  · calc (ρ / 2 ^ s : ℝ) ≤ 2 ^ t / 2 ^ s := div_le_div_of_nonneg_right (by exact_mod_cast hρ) (by positivity)
      _ = 2 ^ ((t : ℝ) - s) := by rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

private theorem sq_mul_le (pos : 0 < ε) (lt : ε < 1) (M : ℕ) : ε ^ 2 * M ≤ ε * M := by
  linarith [mul_le_mul_of_nonneg_left lt.le (by positivity : 0 ≤ ε * M)]

/-- **Theorem 1.2(a).** -/
theorem Bilinears.pr_not_regular_below (pos : 0 < ε) (lt : ε < 1) (variables_pos : 0 < m + n)
    (overdetermined : 23040 * (m + n) ≤ ε ^ 2 * M) :
    (unif (Bilinears M m n)).pr (fun f => ∃ a b : ℕ, (√a + √b) ^ 2 ≤ (1 - ε) * (m * n / M) ∧ ¬ f.RegularUpTo a b)
      ≤ (2 : ℝ) ^ (-(ε * M / 4)) := by
  classical
  have sum_pos : (0 : ℝ) < m + n := by exact_mod_cast variables_pos
  have linear := overdetermined.trans (sq_mul_le pos lt M)
  have more : (m + n : ℝ) ≤ M := by linarith [mul_le_mul_of_nonneg_right lt.le (Nat.cast_nonneg (α := ℝ) M)]
  have hM : (0 : ℝ) < M := sum_pos.trans_le more
  obtain ⟨s, margin, small⟩ :=
    exists_spare (M := M) (t := (m + n) + (m + n) + (m + n)) pos (by omega) (by push_cast; linarith)
  let B := {d ∈ range (m + n + 1) ×ˢ range (m + n + 1) | (√d.1 + √d.2) ^ 2 * M ≤ (1 - ε) * (m * n)}
  refine (Law.pr_mono _ ?_).trans ((pr_exists_not_regularUpTo_le B (ρ := 2 ^ (m + n)) (s := s)
    (fun d _ => (monomialsUpTo_mul_le _ _ _ _).trans (monomialsUpTo_le_two_pow _ _)) fun d hd => ?_).trans (small _ ?_))
  · rintro f ⟨a, b, below, bad⟩
    rw [← mul_div_assoc, le_div_iff₀ hM] at below
    have total : (a + b : ℝ) ≤ (√a + √b) ^ 2 := by
      simpa using pow_add_pow_le (Real.sqrt_nonneg a) (Real.sqrt_nonneg b) two_ne_zero
    have : (a + b : ℝ) ≤ m + n := by
      refine le_of_mul_le_mul_right ?_ hM
      linarith [mul_le_mul_of_nonneg_right total hM.le, mul_le_mul_of_nonneg_left more sum_pos.le,
        (by positivity : 0 ≤ (1 + ε) * (m * n) + m ^ 2 + n ^ 2)]
    have : a + b ≤ m + n := by exact_mod_cast this
    exact ⟨(a, b), mem_filter.2 ⟨by simp only [mem_product, mem_range]; omega, below⟩, bad⟩
  · refine hasBilinearExample_of_below (ε := ε / 4) (by positivity) (by linarith)
      (Nat.add_pos_left (Nat.cast_pos.1 hM) _) ?_ (margin _ _ (by positivity) (by positivity) (mem_filter.1 hd).2)
    push_cast
    linarith [(by positivity : 0 ≤ ε ^ 2 * s)]
  · rw [pow_add _ _ (m + n), pow_add _ _ (m + n)]
    refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
    rw [card_product, card_range]
    exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self

theorem sq_sqrt_add_sqrt_le (a b : ℕ) : (√a + √b) ^ 2 ≤ 2 * ((a + b : ℕ) : ℝ) := by
  simpa using add_sq_le (a := √a) (b := √b)

/-- **Quadratic examples exist up to the degree `n² / (8M)`,** less a margin. Split the variables into two halves. The
line `a + b = D` lies below the curve, because `(√a + √b)² ≤ 2 (a + b)`. -/
theorem hasQuadraticExample_of_below (pos : 0 < ε) (lt : ε < 1) (hn : 0 < n) (overdetermined : 23040 * n ≤ ε ^ 2 * M)
    (below : 8 * D * M ≤ (1 - ε) * (n : ℝ) ^ 2) : HasQuadraticExample M n D := by
  obtain rfl | hD := D.eq_zero_or_pos
  · exact ⟨0, Quadratics.regularUpTo_of_lt _ two_pos⟩
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have linear : 6 * n ≤ ε * M := by linarith [sq_mul_le pos lt M]
  have spare : 48 * (D * n) ≤ ε * (n : ℝ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left linear (Nat.cast_nonneg (α := ℝ) D), mul_le_mul_of_nonneg_left below pos.le,
      sq_nonneg (ε * n)]
  have Dn : (1 : ℝ) ≤ D * n := by exact_mod_cast Nat.mul_pos hD hn
  have le : D ≤ n := Nat.cast_le (α := ℝ).1 <|
    le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right lt.le (sq_nonneg (n : ℝ))]) n_pos
  obtain ⟨p, q, sum, halves⟩ : ∃ p q : ℕ, p + q = n ∧ (n : ℝ) ^ 2 ≤ 4 * (p * q) + 1 := by
    obtain ⟨p, rfl | rfl⟩ : ∃ p, n = p + p ∨ n = p + (p + 1) := ⟨n / 2, by omega⟩ <;>
      exact ⟨_, _, rfl, by push_cast; linarith⟩
  rw [← sum]
  refine hasQuadraticExample_of_bilinear (s := 3 * n) ?_ fun a b total => ?_
  · rw [sum]
    calc (D + 1) * monomialsUpTo n D ≤ 2 ^ n * 2 ^ n :=
          Nat.mul_le_mul (le.trans_lt Nat.lt_two_pow_self) (monomialsUpTo_le_two_pow _ _)
      _ < 2 ^ (3 * n) := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  have line : (√a + √b) ^ 2 ≤ 2 * (D : ℝ) := total ▸ sq_sqrt_add_sqrt_le a b
  refine hasBilinearExample_of_below (ε := ε / 4) (by positivity) (by linarith) (by omega) ?_
    ((mul_le_mul_of_nonneg_right line (Nat.cast_nonneg _)).trans ?_) <;> push_cast
  · rw [← Nat.cast_add, sum]
    linarith [(by positivity : 0 ≤ ε ^ 2 * n)]
  · linarith [mul_le_mul_of_nonneg_left halves (by linarith : 0 ≤ 1 - ε / 4)]

/-- **Theorem 1.1(a).** -/
theorem Quadratics.pr_not_regular_below (pos : 0 < ε) (lt : ε < 1) (hn : 0 < n)
    (overdetermined : 368640 * n ≤ ε ^ 2 * M) :
    (unif (Quadratics M n)).pr (fun f => ¬ f.RegularUpTo ⌊(1 - ε) * (n : ℝ) ^ 2 / (8 * M)⌋₊)
      ≤ (2 : ℝ) ^ (-(ε * M / 4)) := by
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : (0 : ℝ) < M := pos_of_mul_pos_right (by linarith) (sq_nonneg ε)
  have below := Nat.floor_le (a := (1 - ε) * (n : ℝ) ^ 2 / (8 * M)) (by have := sub_pos.2 lt; positivity)
  generalize ⌊(1 - ε) * (n : ℝ) ^ 2 / (8 * M)⌋₊ = D at below
  rw [le_div_iff₀ (by positivity)] at below
  obtain ⟨s, margin, small⟩ := exists_spare (M := M) pos hn (by linarith [sq_mul_le pos lt M])
  have larger : HasQuadraticExample (M + s) n D :=
    hasQuadraticExample_of_below (ε := ε / 4) (by positivity) (by linarith) hn
      (by push_cast; linarith [(by positivity : 0 ≤ ε ^ 2 * s)])
      (margin _ _ (by positivity) (by positivity) (by linarith))
  exact larger.pr_le.trans (small _ (monomialsUpTo_le_two_pow n D))

end DegreeFalls
