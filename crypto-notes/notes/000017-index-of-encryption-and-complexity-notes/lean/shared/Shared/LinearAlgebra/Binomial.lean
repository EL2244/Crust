import Shared.LinearAlgebra.Estimates

/-! # Estimates of factorials and binomial coefficients

The bounds that need no Stirling's formula: `(n/k)^k ≤ C(n,k) ≤ (en/k)^k`, partial sums, ratios, the birthday product,
Vandermonde's identity and the central coefficient. -/

open Finset
open Real (exp)

namespace Nat

variable {j k m n : ℕ}

/-! ## Factorials -/

theorem pow_self_le_exp_mul_factorial (n : ℕ) : (n : ℝ) ^ n ≤ exp n * n ! :=
  (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp _ n.cast_nonneg n)

theorem div_exp_one_pow_le_factorial (n : ℕ) : (n / exp 1 : ℝ) ^ n ≤ n ! := by
  rw [_root_.div_pow, Real.exp_one_pow, div_le_iff₀' (Real.exp_pos _)]; exact pow_self_le_exp_mul_factorial n

theorem pow_self_le_three_pow_mul_factorial (n : ℕ) : n ^ n ≤ 3 ^ n * n ! := by
  have h3 := Real.exp_one_lt_three.le
  have : (n : ℝ) ^ n ≤ 3 ^ n * n ! := (pow_self_le_exp_mul_factorial n).trans (by rw [← Real.exp_one_pow]; gcongr)
  exact_mod_cast this

theorem mul_log_sub_le_log_factorial (n : ℕ) : n * Real.log n - n ≤ Real.log n ! := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have := Real.log_le_log (by positivity) (div_exp_one_pow_le_factorial n)
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_exp] at this
  linarith

theorem log_factorial_le_mul_log (n : ℕ) : Real.log n ! ≤ n * Real.log n := by
  rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast factorial_le_pow n)

theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1)! := by
  simpa [Nat.add_comm] using factorial_mul_pow_le_factorial (m := 1) (n := n)

/-! ## Ratios -/

theorem descFactorial_mul_pow_le (h : m ≤ n) (k : ℕ) : m.descFactorial k * n ^ k ≤ n.descFactorial k * m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (m - k) * n ≤ (n - k) * m := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm m n]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _
    rw [descFactorial_succ, descFactorial_succ, Nat.pow_succ', Nat.pow_succ', mul_mul_mul_comm, mul_mul_mul_comm (n - k)]
    exact Nat.mul_le_mul this ih

theorem choose_mul_pow_le_choose_mul_pow (h : m ≤ n) (k : ℕ) : m.choose k * n ^ k ≤ n.choose k * m ^ k := by
  have := descFactorial_mul_pow_le h k
  simp only [descFactorial_eq_factorial_mul_choose, Nat.mul_assoc] at this
  exact Nat.le_of_mul_le_mul_left this k.factorial_pos

/-- A random `k`-subset of `n` points lies within `m` given points with probability at most `(m/n)^k`. -/
theorem choose_div_choose_le_pow (h : m ≤ n) (k : ℕ) : (m.choose k / n.choose k : ℝ) ≤ (m / n : ℝ) ^ k := by
  rcases n.eq_zero_or_pos with rfl | hn
  · cases k <;> simp
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [_root_.div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m : ℝ) ^ k)]
  exact_mod_cast choose_mul_pow_le_choose_mul_pow h k

theorem pow_le_choose_div_choose (hk : k ≤ n) (m : ℕ) : ((m + 1 - k : ℕ) / n : ℝ) ^ k ≤ m.choose k / n.choose k := by
  have h0 : (0 : ℝ) < n.choose k := by exact_mod_cast choose_pos hk
  rw [_root_.div_pow, ← div_div_div_cancel_right₀ (c := (k ! : ℝ)) (by positivity)]
  exact div_le_div₀ (by positivity) (pow_le_choose k m) h0 (choose_le_pow_div k n)

/-- A random `k`-subset of `n` points contains `j` given points with probability at most `(k/n)^j`. -/
theorem choose_sub_div_choose_le_pow (hj : j ≤ k) (hk : k ≤ n) :
    ((n - j).choose (k - j) / n.choose k : ℝ) ≤ (k / n : ℝ) ^ j := by
  refine le_trans (le_of_eq ?_) (choose_div_choose_le_pow hk j)
  rw [div_eq_div_iff (by exact_mod_cast (choose_pos hk).ne') (by exact_mod_cast (choose_pos (hj.trans hk)).ne'),
    mul_comm, mul_comm (k.choose j : ℝ)]
  exact_mod_cast (choose_mul hj).symm

theorem cast_choose_succ_right (n k : ℕ) : (n.choose (k + 1) : ℝ) = n.choose k * ((n - k) / (k + 1)) := by
  rcases lt_or_ge n k with h | h
  · simp [choose_eq_zero_of_lt h, choose_eq_zero_of_lt (lt_succ_of_lt h)]
  · rw [← mul_div_assoc, _root_.eq_div_iff (by positivity), ← cast_sub h]; exact_mod_cast choose_succ_right_eq n k

/-- Binomial coefficients increase up to the middle. -/
theorem choose_le_choose_of_le_half (hj : j ≤ k) (hk : k ≤ n / 2) : n.choose j ≤ n.choose k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (choose_le_succ_of_lt_half_left hk)

/-! ## Single coefficients and partial sums -/

theorem pow_le_choose_mul_pow (hk : k ≤ n) : n ^ k ≤ n.choose k * k ^ k := by
  simpa using choose_mul_pow_le_choose_mul_pow hk k

theorem div_pow_le_choose (hk : k ≤ n) : (n / k : ℝ) ^ k ≤ n.choose k := by
  rw [_root_.div_pow]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) (by exact_mod_cast pow_le_choose_mul_pow hk)

theorem choose_le_exp_mul_div_pow (n k : ℕ) : (n.choose k : ℝ) ≤ (exp 1 * n / k) ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  calc (n.choose k : ℝ) ≤ n ^ k / k ! := choose_le_pow_div k n
    _ ≤ n ^ k / (k / exp 1) ^ k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (div_exp_one_pow_le_factorial k)
    _ = _ := by rw [← _root_.div_pow, div_div_eq_mul_div, mul_comm]

theorem sum_choose_mul_pow_le_one_add_pow {t : ℝ} (h0 : 0 ≤ t) (n : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, n.choose i * t ^ i ≤ (1 + t) ^ n :=
  calc ∑ i ∈ s, n.choose i * t ^ i ≤ ∑ i ∈ s ∪ range (n + 1), n.choose i * t ^ i :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => by positivity
    _ = ∑ i ∈ range (n + 1), n.choose i * t ^ i := (sum_subset subset_union_right fun i _ hi => by
        rw [choose_eq_zero_of_lt (by rw [mem_range] at hi; omega), cast_zero, zero_mul]).symm
    _ = _ := by rw [add_comm 1 t, _root_.add_pow]; simp only [_root_.one_pow, _root_.mul_one, mul_comm]

/-- Chernoff's trick for a partial sum of binomial coefficients. -/
theorem sum_choose_le_one_add_pow_div {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (n k : ℕ) :
    ∑ i ∈ range (k + 1), (n.choose i : ℝ) ≤ (1 + t) ^ n / t ^ k := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_choose_mul_pow_le_one_add_pow h0.le n (range (k + 1)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1 (le_of_lt_succ (mem_range.1 hi))) (by positivity)

theorem sum_choose_le_exp_mul_div_pow (hk : k ≤ n) : ∑ i ∈ range (k + 1), (n.choose i : ℝ) ≤ (exp 1 * n / k) ^ k := by
  rcases k.eq_zero_or_pos with rfl | h0
  · simp
  have hn : 0 < n := by omega
  calc _ ≤ (1 + k / n : ℝ) ^ n / (k / n : ℝ) ^ k :=
        sum_choose_le_one_add_pow_div (by positivity) ((div_le_one (by positivity)).2 (cast_le.2 hk)) n k
    _ ≤ exp k / (k / n : ℝ) ^ k := div_le_div_of_nonneg_right (Real.one_add_div_pow_le_exp k.cast_nonneg n) (by positivity)
    _ = _ := by rw [← Real.exp_one_pow, ← _root_.div_pow, div_div_eq_mul_div]

theorem sum_choose_le_add_one_pow (n k : ℕ) : ∑ i ∈ range (k + 1), n.choose i ≤ (n + 1) ^ k := by
  rw [_root_.add_pow]
  refine sum_le_sum fun i hi => (choose_le_pow n i).trans ?_
  rw [Nat.one_pow, Nat.mul_one]
  exact Nat.le_mul_of_pos_right _ (choose_pos (le_of_lt_succ (mem_range.1 hi)))

/-- Below the middle, a partial sum is at most its last term times a geometric series. -/
theorem sum_choose_le_choose_mul (hk : 2 * k ≤ n) :
    ∑ i ∈ range (k + 1), (n.choose i : ℝ) ≤ n.choose k * ((n - k + 1) / (n - 2 * k + 1)) := by
  induction k with
  | zero => simp [_root_.div_self (cast_add_one_ne_zero (R := ℝ) n)]
  | succ k ih =>
    have h : (2 * (k + 1) : ℝ) ≤ n := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 : ((n - k + 1) / (n - 2 * k + 1) : ℝ) ≤ (n - k) / (n - 2 * (k + 1) + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h2 := (ih (by omega)).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 := cast_choose_succ_right n k
    rw [← mul_div_assoc, _root_.eq_div_iff (by positivity)] at h3
    rw [sum_range_succ, cast_add_one]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)] at h2 ⊢
    linarith

/-! ## The birthday product `n (n - 1) ⋯ (n - k + 1) / n ^ k` -/

theorem descFactorial_div_pow_eq_prod (hk : k ≤ n) : (n.descFactorial k / n ^ k : ℝ) = ∏ i ∈ range k, (1 - i / n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (n : ℝ) ≠ 0 := cast_ne_zero.2 (by omega)
    rw [prod_range_succ, ← ih (by omega), descFactorial_succ, cast_mul, cast_sub (by omega), _root_.pow_succ]
    field_simp

private theorem sum_range_div (k : ℕ) (x : ℝ) : ∑ i ∈ range k, (i / x : ℝ) = k * (k - 1) / (2 * x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem div_le_one_of_mem (hk : k ≤ n) : ∀ i ∈ range k, (i / n : ℝ) ≤ 1 := fun _ hi =>
  div_le_one_of_le₀ (cast_le.2 ((mem_range.1 hi).le.trans hk)) n.cast_nonneg

theorem descFactorial_div_pow_le_exp (n k : ℕ) : (n.descFactorial k / n ^ k : ℝ) ≤ exp (-(k * (k - 1) / (2 * n))) := by
  rcases lt_or_ge n k with h | h
  · rw [descFactorial_of_lt h, cast_zero, _root_.zero_div]; positivity
  · rw [descFactorial_div_pow_eq_prod h, ← sum_range_div]
    exact Real.prod_one_sub_le_exp_neg_sum _ (div_le_one_of_mem h)

theorem one_sub_le_descFactorial_div_pow (hn : 0 < n) (k : ℕ) :
    (1 - k * (k - 1) / (2 * n) : ℝ) ≤ n.descFactorial k / n ^ k := by
  rcases lt_or_ge n k with h | h
  · have h1 : (n + 1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [descFactorial_of_lt h, cast_zero, _root_.zero_div, sub_nonpos, one_le_div (by positivity)]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [descFactorial_div_pow_eq_prod h, ← sum_range_div]
    exact Real.one_sub_sum_le_prod_one_sub _ (fun _ _ => by positivity) (div_le_one_of_mem h)

theorem exp_le_descFactorial_div_pow (hk : 2 * k ≤ n) : exp (-(k * (k - 1) / n)) ≤ n.descFactorial k / n ^ k := by
  rw [descFactorial_div_pow_eq_prod (by omega)]
  refine le_trans (le_of_eq ?_) (Real.exp_neg_two_mul_sum_le_prod_one_sub _ (fun _ _ => by positivity) fun i hi => ?_)
  · rw [sum_range_div]; congr 1; ring
  · have : (2 * i : ℝ) ≤ n := by rw [mem_range] at hi; exact_mod_cast (by omega : 2 * i ≤ n)
    exact div_le_of_le_mul₀ n.cast_nonneg (by norm_num) (by linarith)

/-! ## Vandermonde's identity -/

theorem add_choose_eq_sum_range (m n k : ℕ) : (m + n).choose k = ∑ i ∈ range (k + 1), m.choose i * n.choose (k - i) := by
  rw [add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem choose_mul_choose_le_add_choose (m n j k : ℕ) : m.choose j * n.choose k ≤ (m + n).choose (j + k) := by
  rw [add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2) (a := (j, k)) (fun _ _ => Nat.zero_le _)
    (mem_antidiagonal.2 rfl)

/-! ## The central coefficient -/

theorem cast_centralBinom_succ (n : ℕ) : (centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) / (n + 1) * centralBinom n := by
  rw [div_mul_eq_mul_div, _root_.eq_div_iff (by positivity), mul_comm]; exact_mod_cast succ_mul_centralBinom_succ n

theorem centralBinom_sq_mul_le (n : ℕ) : (centralBinom n : ℝ) ^ 2 * (3 * n + 1) ≤ (4 ^ n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2 * (2 * n + 1) / (n + 1) : ℝ) ^ 2 * (3 * (n + 1) + 1) ≤ 16 * (3 * n + 1) := by
      rw [_root_.div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    rw [cast_centralBinom_succ, cast_add_one, _root_.pow_succ 4 n]
    generalize (2 * (2 * n + 1) / (n + 1) : ℝ) = r at *
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (centralBinom n : ℝ))]

theorem le_centralBinom_sq_mul (hn : 0 < n) : (4 ^ n : ℝ) ^ 2 ≤ (centralBinom n : ℝ) ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [cast_centralBinom_succ]; norm_num
  | succ n _ ih =>
    have h : 16 * (4 * n) ≤ (2 * (2 * n + 1) / (n + 1) : ℝ) ^ 2 * (4 * (n + 1)) := by
      rw [_root_.div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    rw [cast_centralBinom_succ, cast_add_one, _root_.pow_succ 4 n]
    generalize (2 * (2 * n + 1) / (n + 1) : ℝ) = r at *
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (centralBinom n : ℝ))]

private theorem le_div_sqrt {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (h : a ^ 2 * c ≤ b ^ 2) : a ≤ b / √c := by
  rw [← Real.sqrt_sq hb, ← Real.sqrt_div' _ hc.le]; exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).2 h)

private theorem div_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (h : b ^ 2 ≤ a ^ 2 * c) : b / √c ≤ a := by
  rw [← Real.sqrt_sq hb, ← Real.sqrt_div' _ hc.le]; exact Real.sqrt_le_iff.2 ⟨ha, (div_le_iff₀ hc).2 h⟩

theorem centralBinom_le_four_pow_div_sqrt (n : ℕ) : (centralBinom n : ℝ) ≤ 4 ^ n / √(3 * n + 1) :=
  le_div_sqrt (by positivity) (by positivity) (centralBinom_sq_mul_le n)

theorem four_pow_div_sqrt_le_centralBinom (hn : 0 < n) : 4 ^ n / √(4 * n) ≤ centralBinom n :=
  div_sqrt_le (by positivity) (by positivity) (by positivity) (le_centralBinom_sq_mul hn)

theorem centralBinom_succ_eq_two_mul_choose (n : ℕ) : centralBinom (n + 1) = 2 * (2 * n + 1).choose n := by
  rw [centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, choose_succ_succ', choose_symm_half]
  omega

/-- The largest probability of the binomial distribution, for even and odd `n` at once. -/
theorem choose_half_eq (n : ℕ) : (n.choose (n / 2) : ℝ) = 2 ^ n * (centralBinom ((n + 1) / 2) / 4 ^ ((n + 1) / 2)) := by
  have h4 (m : ℕ) : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [_root_.pow_mul]; norm_num
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  · rw [show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, h4, mul_div_cancel₀ _ (by positivity),
      centralBinom_eq_two_mul_choose]
  · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega, centralBinom_succ_eq_two_mul_choose,
      _root_.pow_succ, _root_.pow_succ, h4, ← mul_div_assoc, _root_.eq_div_iff (by positivity)]
    push_cast; ring

theorem choose_le_two_pow_div_sqrt (n k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ n / √(n + 1) := by
  refine (cast_le.2 (choose_le_middle k n)).trans ?_
  rw [choose_half_eq, div_eq_mul_inv ((2 : ℝ) ^ n)]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).2 ?_) (by positivity)
  rw [← div_eq_mul_inv]
  refine (centralBinom_le_four_pow_div_sqrt _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n + 1 ≤ 3 * ((n + 1) / 2) + 1))

theorem two_pow_div_sqrt_le_choose_half (n : ℕ) : 2 ^ n / √(2 * (n + 1)) ≤ n.choose (n / 2) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact div_sqrt_le (by positivity) (by positivity) (by positivity) (by norm_num)
  rw [choose_half_eq, div_eq_mul_inv ((2 : ℝ) ^ n)]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 ?_) (by positivity)
  have hm : 0 < (n + 1) / 2 := by omega
  rw [← div_eq_mul_inv]
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (four_pow_div_sqrt_le_centralBinom hm)
  exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 * ((n + 1) / 2) ≤ 2 * (n + 1)))

end Nat
