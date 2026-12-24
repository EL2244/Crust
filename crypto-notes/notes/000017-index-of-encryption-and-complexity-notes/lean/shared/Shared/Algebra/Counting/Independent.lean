import Mathlib

/-! The number of linearly independent tuples in a vector space over a finite field. -/

noncomputable section

open Finset Module

/-- The fraction of `k`-tuples that are linearly independent in a space of dimension `n` over a field with `q` elements
(see `card_linearIndependent_eq_fraction`). -/
def independentFraction (q : ℝ) (n k : ℕ) : ℝ := ∏ i ∈ range k, (1 - q ^ i / q ^ n)

section Fraction

variable {q : ℝ} {n k : ℕ}

private theorem factor_nonneg (hq : 2 ≤ q) {i : ℕ} (h : i ≤ n) : 0 ≤ 1 - q ^ i / q ^ n :=
  sub_nonneg.2 ((div_le_one (pow_pos (by linarith) _)).2 (pow_le_pow_right₀ (by linarith) h))

theorem independentFraction_eq_zero (hq : 2 ≤ q) (h : n < k) : independentFraction q n k = 0 :=
  prod_eq_zero (mem_range.2 h) (by rw [div_self (pow_pos (by linarith) _).ne', sub_self])

theorem independentFraction_nonneg (hq : 2 ≤ q) : 0 ≤ independentFraction q n k := by
  obtain h | h := lt_or_ge n k
  · exact (independentFraction_eq_zero hq h).ge
  · exact prod_nonneg fun i hi => factor_nonneg hq ((mem_range.1 hi).le.trans h)

theorem independentFraction_succ :
    independentFraction q n (k + 1) = independentFraction q n k * (1 - q ^ k / q ^ n) := prod_range_succ _ _

theorem independentFraction_succ_succ (hq : q ≠ 0) :
    independentFraction q (n + 1) (k + 1) = independentFraction q n k * (1 - 1 / q ^ (n + 1)) := by
  rw [independentFraction, prod_range_succ', pow_zero]
  congr 1
  exact prod_congr rfl fun i _ => by rw [pow_succ, pow_succ, mul_div_mul_right _ _ hq]

theorem independentFraction_le_one (hq : 2 ≤ q) : independentFraction q n k ≤ 1 := by
  have : 0 < q := by linarith
  induction k with
  | zero => simp [independentFraction]
  | succ k ih =>
    rw [independentFraction_succ]
    exact (mul_le_of_le_one_right (independentFraction_nonneg hq) (sub_le_self _ (by positivity))).trans ih

theorem independentFraction_mono (hq : 2 ≤ q) {m : ℕ} (hk : k ≤ m) (hm : m ≤ n) :
    independentFraction q m k ≤ independentFraction q n k := by
  have : 0 < q := by linarith
  induction k with
  | zero => simp [independentFraction]
  | succ k ih =>
    rw [independentFraction_succ, independentFraction_succ]
    exact mul_le_mul (ih (by omega)) (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith) hm)) _) (factor_nonneg hq (by omega)) (independentFraction_nonneg hq)

/-- The union bound over the first vector that depends on the earlier ones. -/
theorem one_sub_independentFraction_le (hq : 2 ≤ q) :
    1 - independentFraction q n k ≤ (q ^ k - 1) / ((q - 1) * q ^ n) := by
  have h0 : 0 < q := by linarith
  have h1 : q - 1 ≠ 0 := by linarith
  induction k with
  | zero => simp [independentFraction]
  | succ k ih =>
    have h : independentFraction q n k * (q ^ k / q ^ n) ≤ q ^ k / q ^ n :=
      mul_le_of_le_one_left (by positivity) (independentFraction_le_one hq)
    have e : (q ^ (k + 1) - 1) / ((q - 1) * q ^ n) = (q ^ k - 1) / ((q - 1) * q ^ n) + q ^ k / q ^ n := by
      rw [← mul_div_mul_left (q ^ k) _ h1, ← add_div]; congr 1; ring
    rw [independentFraction_succ, e, mul_sub, mul_one]
    linarith

/-- At least a quarter of the tuples are independent, as long as any are. -/
theorem quarter_lt_independentFraction (hq : 2 ≤ q) (h : k ≤ n) : 1 / 4 < independentFraction q n k := by
  have h0 : 0 < q := by linarith
  have small (j : ℕ) : 1 / q ^ j ≤ (1 / 2) ^ j := by
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hq j)
  have key (k : ℕ) : 1 / 4 + (1 / 2) ^ k / 4 ≤ independentFraction q (k + 1) (k + 1) := by
    induction k with
    | zero =>
      have := small 1
      rw [independentFraction_succ_succ h0.ne', independentFraction, prod_range_zero, pow_zero, zero_add]
      linarith
    | succ k ih =>
      have a := small (k + 1 + 1)
      rw [pow_succ (1 / 2 : ℝ), pow_succ (1 / 2 : ℝ)] at a
      have b : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have c : (0 : ℝ) < (1 / 2) ^ k := by positivity
      rw [independentFraction_succ_succ h0.ne', pow_succ (1 / 2 : ℝ)]
      generalize (1 / 2 : ℝ) ^ k = x at *
      refine le_trans ?_ (mul_le_mul ih (show 1 - x / 4 ≤ _ by linarith) (by linarith) (independentFraction_nonneg hq))
      nlinarith
  refine lt_of_lt_of_le ?_ (independentFraction_mono hq le_rfl h)
  obtain _ | k := k
  · norm_num [independentFraction]
  · exact (lt_add_of_pos_right _ (by positivity)).trans_le (key k)

end Fraction

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

variable (K) in
theorem two_le_cast_card : (2 : ℝ) ≤ Fintype.card K := by
  exact_mod_cast Fintype.one_lt_card (α := K)

theorem card_linearIndependent_eq_prod_range (k : ℕ) : Nat.card {s : Fin k → V // LinearIndependent K s} =
    ∏ i ∈ range k, (Fintype.card K ^ finrank K V - Fintype.card K ^ i) := by
  obtain h | h := le_or_gt k (finrank K V)
  · rw [card_linearIndependent h, prod_range]
  · have : IsEmpty {s : Fin k → V // LinearIndependent K s} :=
      ⟨fun s => h.not_ge (by simpa using s.2.fintype_card_le_finrank)⟩
    rw [Nat.card_of_isEmpty, prod_eq_zero (mem_range.2 h) (by exact Nat.sub_self _)]

theorem card_linearIndependent_eq_fraction (ι : Type*) [Fintype ι] :
    (Nat.card {s : ι → V // LinearIndependent K s} : ℝ) =
      (Fintype.card K : ℝ) ^ (finrank K V * Fintype.card ι) *
        independentFraction (Fintype.card K) (finrank K V) (Fintype.card ι) := by
  have hq := two_le_cast_card K
  have e : {s : ι → V // LinearIndependent K s} ≃ {s : Fin (Fintype.card ι) → V // LinearIndependent K s} :=
    ((Fintype.equivFin ι).arrowCongr (.refl V)).subtypeEquiv fun s =>
      (linearIndependent_equiv (Fintype.equivFin ι).symm).symm
  rw [Nat.card_congr e, card_linearIndependent_eq_prod_range]
  clear e
  generalize Fintype.card ι = k
  obtain h | h := lt_or_ge (finrank K V) k
  · rw [independentFraction_eq_zero hq h, prod_eq_zero (mem_range.2 h) (by exact Nat.sub_self _)]; simp
  rw [pow_mul, independentFraction, Nat.cast_prod, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos ((mem_range.1 hi).le.trans h)), mul_sub, mul_one,
    mul_div_cancel₀ _ (pow_pos (by linarith) _).ne', Nat.cast_pow, Nat.cast_pow]
