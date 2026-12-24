import DegreeFalls.Curve
import DegreeFalls.Thresholds.Examples

/-!
# Where the square roots come from

Choosing the degrees of the curve in Proposition 6.1. With `α ≥ √a` and `β ≥ √b`, the best compromise is
`kx ≈ n / (α (α + β))` and `ky ≈ m / (β (α + β))`. The budgets then allow `N ≈ α β kx ky = mn / (α + β)²` points, and
the parity checks take only a small part of these (Sections 3 and 7.1).
-/

namespace DegreeFalls

/-- The hypotheses of `ExamplesFromACurve` for `M` forms, in natural numbers and with the number of parity checks filled
in. -/
def MeetsBudgets (M m n a b kx ky N : ℕ) : Prop :=
  (Odd kx ∧ 3 ≤ kx ∧ N + kx * (a + ky * b) ≤ kx * m) ∧ (Odd ky ∧ 3 ≤ ky ∧ N + ky * (b + kx * a) ≤ ky * n) ∧
    M + (N / min kx ky + 1 + kx * a + ky * b) ≤ N
  deriving Decidable

variable {M m n a b : ℕ}

theorem MeetsBudgets.hasExample {kx ky N : ℕ} (h : MeetsBudgets M m n a b kx ky N) (hM : 0 < M) :
    HasBilinearExample M m n a b := by
  by_cases zero : a = 0 ∨ b = 0
  · exact ⟨0, Bilinears.regularUpTo_of_zero _ zero⟩
  obtain ⟨⟨oddx, threex, budgetx⟩, ⟨oddy, threey, budgety⟩, checks⟩ := h
  have budgetz : N ≤ min kx ky * (N / min kx ky + 1) := (Nat.lt_mul_div_succ N (by omega)).le
  generalize N / min kx ky + 1 = q at checks budgetz
  refine HasBilinearExample.of_le (examples_from_a_curve m n a b kx ky (q + kx * a + ky * b) N (by omega) (by omega)
    oddx oddy threex threey (by omega) ?_ ?_ ?_) (by omega)
  · linarith [(by exact_mod_cast budgetx : (N + kx * (a + ky * b) : ℤ) ≤ kx * m)]
  · linarith [(by exact_mod_cast budgety : (N + ky * (b + kx * a) : ℤ) ≤ ky * n)]
  · generalize min kx ky = kz at budgetz
    push_cast
    linarith [(by exact_mod_cast budgetz : (N : ℤ) ≤ kz * q)]

/-- The ideal degrees `X` and `Y` of the curve leave a margin `δ`, and `M` is large compared with `m + n`. -/
private structure Compromise (M m n a b : ℕ) (α β X Y δ : ℝ) : Prop where
  pos : 0 < α ∧ 0 < β ∧ 0 < X ∧ 0 < Y ∧ 0 < δ
  degree_x : 1 ≤ a ∧ a ≤ α ^ 2 ∧ δ * (α + β) ≤ α ∧ n = X * (α * (α + β))
  degree_y : 1 ≤ b ∧ b ≤ β ^ 2 ∧ δ * (α + β) ≤ β ∧ m = Y * (β * (α + β))
  margin : M ≤ (1 - δ) ^ 2 * (X * Y * α * β)
  overdetermined : 40 * (m + n) ≤ δ ^ 2 * M

variable {α β X Y δ : ℝ}

private theorem Compromise.symm (h : Compromise M m n a b α β X Y δ) : Compromise M n m b a β α Y X δ :=
  ⟨by have := h.pos; tauto, add_comm α β ▸ h.degree_y, add_comm α β ▸ h.degree_x, by linarith [h.margin],
    by linarith [h.overdetermined]⟩

private theorem Compromise.small (h : Compromise M m n a b α β X Y δ) : δ ≤ 1 ∧ 40 * (m + n) ≤ δ * M := by
  obtain ⟨hα, hβ, -, -, hδ⟩ := h.pos
  have : δ ≤ 1 := le_of_mul_le_mul_right (by linarith [h.degree_x.2.2.1]) (add_pos hα hβ)
  exact ⟨this, by linarith [h.overdetermined, mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ δ * M)]⟩

private theorem Compromise.large (h : Compromise M m n a b α β X Y δ) : 40 ≤ δ ^ 2 * X := by
  obtain ⟨hα, hβ, hX, hY, hδ⟩ := h.pos
  have hm := h.degree_y.2.2.2
  have product : 0 < δ * (X * Y * α * β) := by positivity
  have : (M : ℝ) ≤ X * m := by
    rw [hm]
    linarith [h.margin, mul_le_mul_of_nonneg_right h.small.1 product.le, (by positivity : 0 < X * Y * β ^ 2)]
  refine le_of_mul_le_mul_right ?_ (by rw [hm]; positivity : (0 : ℝ) < m)
  linarith [h.overdetermined, mul_le_mul_of_nonneg_left this (sq_nonneg δ), Nat.cast_nonneg (α := ℝ) n]

/-- The largest odd number up to `X` meets the budget of the variables `x` for `(1 + δ) M` points. -/
private theorem Compromise.exists_degree (h : Compromise M m n a b α β X Y δ) :
    ∃ kx : ℕ, Odd kx ∧ 3 ≤ kx ∧ kx ≤ X ∧ 38 ≤ δ * kx ∧ (kx * a : ℝ) ≤ n ∧
      ∀ ky : ℕ, ky ≤ Y → (1 + δ) * M + kx * (a + ky * b) ≤ kx * m := by
  have small := h.small.1
  have X_large := h.large
  have Y_large := h.symm.large
  obtain ⟨⟨hα, hβ, hX, hY, hδ⟩, ⟨-, ha, -, hn⟩, ⟨-, hb, β_large, hm⟩, margin, -⟩ := h
  have product : 0 < X * Y * α * β := by positivity
  have square : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left small hδ.le]
  have X_large' : 40 ≤ δ * X := X_large.trans (mul_le_mul_of_nonneg_right square hX.le)
  have forty : 40 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith [mul_le_mul_of_nonneg_right small hX.le])
  obtain ⟨kx, odd, below, near⟩ : ∃ kx, Odd kx ∧ kx ≤ ⌊X⌋₊ ∧ ⌊X⌋₊ ≤ kx + 1 :=
    ⟨_, odd_two_mul_add_one ((⌊X⌋₊ - 1) / 2), by omega⟩
  have three : 3 ≤ kx := by omega
  have below : (kx : ℝ) ≤ X := (Nat.le_floor_iff hX.le).1 below
  have near : X - 2 ≤ kx := by linarith [Nat.lt_floor_add_one X, (by exact_mod_cast near : (⌊X⌋₊ : ℝ) ≤ kx + 1)]
  refine ⟨kx, odd, three, below, by linarith [mul_le_mul_of_nonneg_left near hδ.le], ?_, fun ky hky => ?_⟩
  · rw [hn]
    exact mul_le_mul below (by linarith [mul_pos hα hβ]) (by positivity) hX.le
  · have a_small : (a : ℝ) ≤ δ / 2 * (Y * α * β) := by
      linarith [mul_le_mul_of_nonneg_right Y_large (sq_nonneg α), sq_nonneg α,
        mul_le_mul_of_nonneg_left (by linarith [mul_pos hδ hβ] : δ * α ≤ β) (by positivity : 0 ≤ δ * Y * α)]
    have left : (1 - δ / 2) * (Y * α * β) ≤ m - a - ky * b := by
      linarith [mul_le_mul hky hb (Nat.cast_nonneg b) hY.le]
    have := mul_le_mul (by linarith : (1 - δ / 2) * X ≤ kx) left
      (mul_nonneg (by linarith) (by positivity)) kx.cast_nonneg
    linarith [mul_le_mul_of_nonneg_left margin (by positivity : 0 ≤ 1 + δ),
      mul_le_mul_of_nonneg_right square (mul_pos hδ product).le, mul_nonneg (sq_nonneg δ) product.le]

private theorem Compromise.hasExample (h : Compromise M m n a b α β X Y δ) : HasBilinearExample M m n a b := by
  obtain ⟨small, few⟩ := h.small
  have hδ := h.pos.2.2.2.2
  obtain ⟨kx, oddx, threex, belowx, largex, pairsx, budgetx⟩ := h.exists_degree
  obtain ⟨ky, oddy, threey, belowy, largey, pairsy, budgety⟩ := h.symm.exists_degree
  have three : (3 : ℝ) ≤ kx * a := by exact_mod_cast Nat.mul_le_mul threex h.degree_x.1
  have δM := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) M)
  have hm := Nat.cast_nonneg (α := ℝ) m
  obtain ⟨N, le, lt⟩ : ∃ N : ℕ, N ≤ (1 + δ) * M ∧ (1 + δ) * M < N + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have checks : M + (N / min kx ky + 1 + kx * a + ky * b) ≤ N := by
    have large : 38 ≤ δ * (min kx ky : ℕ) := by rcases min_choice kx ky with e | e <;> rwa [e]
    generalize min kx ky = kz at large
    have quotient : ((N / kz : ℕ) : ℝ) * kz ≤ N := by exact_mod_cast Nat.div_mul_le_self N kz
    generalize N / kz = q at quotient
    have : (M + (q + 1 + kx * a + ky * b) : ℝ) ≤ N := by
      linarith [mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α := ℝ) q),
        mul_le_mul_of_nonneg_left (by linarith : (q * kz : ℝ) ≤ 2 * M) hδ.le]
    exact_mod_cast this
  have sizes : 40 * (m + n) ≤ M ∧ 3 ≤ n := ⟨by exact_mod_cast few.trans (δM.trans_eq (one_mul _)),
    by exact_mod_cast three.trans pairsx⟩
  refine MeetsBudgets.hasExample ⟨⟨oddx, threex, ?_⟩, ⟨oddy, threey, ?_⟩, checks⟩ (by omega)
  · exact_mod_cast (by linarith [budgetx ky belowy] : (N + kx * (a + ky * b) : ℝ) ≤ kx * m)
  · exact_mod_cast (by linarith [budgety kx belowx] : (N + ky * (b + kx * a) : ℝ) ≤ ky * n)

/-- **Examples exist everywhere below the curve `(√a + √b)² = mn / M`,** up to a margin that vanishes as `M / (m + n)`
grows. -/
theorem hasBilinearExample_of_below {ε : ℝ} (pos : 0 < ε) (lt : ε < 1) (hM : 0 < M)
    (overdetermined : 1440 * (m + n) ≤ ε ^ 2 * M) (below : (√a + √b) ^ 2 * M ≤ (1 - ε) * (m * n)) :
    HasBilinearExample M m n a b := by
  by_cases zero : a = 0 ∨ b = 0
  · exact ⟨0, Bilinears.regularUpTo_of_zero _ zero⟩
  have ha : 0 < a := by omega
  have mn : (0 : ℝ) < m * n := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) below) (by linarith)
  have hm : (0 : ℝ) < m := pos_of_mul_pos_left mn n.cast_nonneg
  have hn : (0 : ℝ) < n := pos_of_mul_pos_right mn m.cast_nonneg
  obtain ⟨ρ, hρ, square⟩ : ∃ ρ : ℝ, 0 < ρ ∧ m * n = ρ ^ 2 * M :=
    ⟨√(m * n / M), by positivity, by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have sum : √a + √b ≤ (1 - ε / 2) * ρ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith) hρ.le)
      (le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 hM))
    rw [square] at below
    linarith [(by positivity : 0 ≤ (ε * ρ) ^ 2 * M)]
  -- Raise `√a` and `√b` so that neither is tiny.
  obtain ⟨α, β, hα, hβ, total⟩ : ∃ α β, √a + ε / 6 * ρ ≤ α ∧ √b + ε / 6 * ρ ≤ β ∧ α + β = (1 - ε / 6) * ρ :=
    ⟨√a + ε / 6 * ρ, (1 - ε / 3) * ρ - √a, le_rfl, by linarith, by ring⟩
  have ερ := mul_pos pos hρ
  have root_a := Real.sqrt_nonneg a
  have root_b := Real.sqrt_nonneg b
  have α_pos : 0 < α := by linarith
  have β_pos : 0 < β := by linarith
  refine Compromise.hasExample (α := α) (β := β) (X := n / (α * (α + β))) (Y := m / (β * (α + β))) (δ := ε / 6)
    ⟨⟨α_pos, β_pos, by positivity, by positivity, by positivity⟩,
      ⟨ha, (Real.sqrt_le_left α_pos.le).1 (by linarith), by rw [total]; linarith [mul_pos pos ερ], by field_simp⟩,
      ⟨by omega, (Real.sqrt_le_left β_pos.le).1 (by linarith), by rw [total]; linarith [mul_pos pos ερ], by field_simp⟩,
      le_of_eq ?_, by linarith⟩
  calc (M : ℝ) = (α + β) ^ 2 * M / (α + β) ^ 2 := by field_simp
    _ = (1 - ε / 6) ^ 2 * (m * n) / (α + β) ^ 2 := by rw [square, total]; ring
    _ = _ := by field_simp

end DegreeFalls
