import Shared.Probability.Concentration.Binomial
import Shared.Probability.Concentration.Chebyshev

/-!
# Noise often has no more errors than expected

The paper appeals to the central limit theorem for this. A probability of `1/4` is all that is needed, and it follows from
comparing neighbouring terms of the binomial distribution: two steps above the mean lose more mass than one step below.
-/

namespace RandomShortening.LPN

variable {n m : ℕ} {p : ℝ}

/-- The ratio of neighbouring terms. -/
theorem binomial_mass_succ (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) :
    (binomial n p).mass (k + 1) * ((k + 1) * (1 - p)) = (binomial n p).mass k * ((n - k) * p) := by
  rw [mass_binomial h0 h1, mass_binomial h0 h1]
  rcases lt_trichotomy k n with lt | rfl | gt
  · have choose : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * (n - k) := by
      rw [← Nat.cast_sub lt.le]
      exact_mod_cast Nat.choose_succ_right_eq n k
    rw [show n - k = n - (k + 1) + 1 by omega]
    linear_combination p ^ (k + 1) * (1 - p) ^ (n - (k + 1) + 1) * choose
  · simp
  · simp [Nat.choose_eq_zero_of_lt gt, Nat.choose_eq_zero_of_lt (gt.trans k.lt_succ_self)]

/-- If the mean is at most `a`, the term at `k + 1` is at most about `a / (k + 1)` times the term at `k`. -/
theorem binomial_mass_succ_le (h0 : 0 ≤ p) (h1 : p ≤ 1 / 3) {a d : ℝ} (mean : n * p ≤ a) (hd : 0 ≤ d) {k : ℕ}
    (near : a ≤ k + 2 * d) : (binomial n p).mass (k + 1) ≤ (a + d) / (k + 1) * (binomial n p).mass k := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 - p)
  have : (n - k) * p ≤ (a + d) * (1 - p) := by
    linarith [mul_le_mul_of_nonneg_left near h0, mul_le_mul_of_nonneg_left h1 hd]
  linarith [binomial_mass_succ (n := n) h0 (by linarith) k, mul_le_mul_of_nonneg_left this ((binomial n p).mass_nonneg k)]

/-- The term `2 j` steps above the mean is hardly larger than the term `j` steps below it. -/
theorem binomial_mass_above_le (h0 : 0 ≤ p) (h1 : p ≤ 1 / 3) (mean : n * p ≤ m + 1) (large : 7 ≤ m) {j k : ℕ}
    (sum : k + j = m) (near : j ≤ k) : (binomial n p).mass (m + 1 + 2 * j) ≤ 9 / 8 * (binomial n p).mass k := by
  have nonneg := (binomial n p).mass_nonneg
  induction j generalizing k with
  | zero =>
    obtain rfl : k = m := sum
    refine (binomial_mass_succ_le h0 h1 mean zero_le_one (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ (nonneg _))
    rw [div_le_iff₀ (by positivity)]
    linarith [show (7 : ℝ) ≤ k by exact_mod_cast large]
  | succ j ih =>
    have up (i : ℕ) := binomial_mass_succ_le h0 h1 mean le_rfl (k := m + 1 + i) (by simp)
    have hm : (m : ℝ) = k + (j + 1) := by exact_mod_cast sum.symm
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have down := binomial_mass_succ_le h0 h1 mean (d := j + 1) (by positivity) (k := k) (by linarith)
    have ratios : (m + 1 : ℝ) / (m + 2 * j + 3) * ((m + 1) / (m + 2 * j + 2)) * ((m + 1 + (j + 1)) / (k + 1)) ≤ 1 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le near
      rw [div_mul_div_comm, div_mul_div_comm, div_le_one (by positivity), hm, ← sub_nonneg]
      push_cast
      ring_nf
      positivity
    calc (binomial n p).mass (m + 1 + (2 * j + 1) + 1)
        ≤ (m + 1) / (m + 2 * j + 3) * (binomial n p).mass (m + 1 + 2 * j + 1) :=
          (up _).trans_eq (by push_cast; ring_nf)
      _ ≤ (m + 1) / (m + 2 * j + 3) * ((m + 1) / (m + 2 * j + 2) * (binomial n p).mass (m + 1 + 2 * j)) := by
          gcongr
          exact (up _).trans_eq (by push_cast; ring_nf)
      _ ≤ (m + 1) / (m + 2 * j + 3) * ((m + 1) / (m + 2 * j + 2) *
            (9 / 8 * ((m + 1 + (j + 1)) / (k + 1) * (binomial n p).mass k))) := by
          gcongr
          linarith [ih (k := k + 1) (by omega) (by omega)]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ratios (nonneg k)]

/-- A binomial variable with a large mean is at most its mean with probability at least `1/4`. -/
theorem quarter_le_pr_binomial (h0 : 0 ≤ p) (h1 : p ≤ 1 / 3) (large : 100 ≤ n * p) :
    1 / 4 ≤ (binomial n p).pr fun k => (k : ℝ) ≤ n * p := by
  set m := ⌊n * p⌋₊
  have below : (m : ℝ) ≤ n * p := Nat.floor_le (by linarith)
  have above : n * p ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have m_large : 7 ≤ m := Nat.le_floor (by push_cast; linarith)
  have step (k : ℕ) : (binomial n p).pr (· < k + 1) = (binomial n p).pr (· < k) + (binomial n p).mass k :=
    (Law.pr_congr _ fun _ => Nat.lt_succ_iff_lt_or_eq).trans (Law.pr_or_of_disjoint _ fun _ => Nat.ne_of_lt)
  have compare (j k : ℕ) (sum : k + j = m) (near : j ≤ k) :
      (binomial n p).pr (· < m + 1 + 2 * j) + 9 / 4 * (binomial n p).pr (· < k + 1) ≤
        13 / 4 * (binomial n p).pr (· < m + 1) := by
    induction j generalizing k with
    | zero => rw [← sum]; simp only [mul_zero, add_zero]; linarith
    | succ j ih =>
      have falls : (binomial n p).mass (m + 1 + 2 * j + 1) ≤ (binomial n p).mass (m + 1 + 2 * j) :=
        (binomial_mass_succ_le h0 h1 above le_rfl (by simp)).trans (mul_le_of_le_one_left (Law.mass_nonneg _ _)
          ((div_le_one (by positivity)).2 (by push_cast; linarith [j.cast_nonneg (α := ℝ)])))
      rw [show m + 1 + 2 * (j + 1) = m + 1 + 2 * j + 1 + 1 from rfl, step (m + 1 + 2 * j + 1), step (m + 1 + 2 * j)]
      linarith [ih (k + 1) (by omega) (by omega), step (k + 1),
        binomial_mass_above_le h0 h1 above m_large (j := j) (k := k + 1) (by omega) (by omega)]
  have tail : (binomial n p).pr (fun k => ¬k < m + 1 + 2 * (m / 2)) ≤ 1 / 10 := by
    refine (Law.pr_mono _ fun k far => ?_).trans
      (((binomial n p).chebyshev (fun k : ℕ => (k : ℝ)) (by linarith : 0 < n * p / 2)).trans ?_)
    · have : (2 * m : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * m ≤ k)
      rw [ex_binomial_cast h0 (by linarith)]
      exact le_abs.2 (.inl (by linarith))
    · rw [variance_binomial h0 (by linarith), div_le_iff₀ (pow_pos (by linarith) 2)]
      linarith [mul_nonneg (by linarith : 0 ≤ n * p) h0, mul_le_mul_of_nonneg_left large (by linarith : 0 ≤ n * p)]
  have : (binomial n p).pr (· < m + 1) ≤ (binomial n p).pr fun k => (k : ℝ) ≤ n * p :=
    Law.pr_mono _ fun k hk => (Nat.cast_le.2 (Nat.le_of_lt_succ hk)).trans below
  rw [Law.pr_not] at tail
  linarith [compare (m / 2) (m - m / 2) (by omega) (by omega), (binomial n p).pr_nonneg (· < m - m / 2 + 1)]

end RandomShortening.LPN
