import Shared.LinearAlgebra.Estimates

/-! # Estimates of finite sums

Geometric sums and their relatives, harmonic sums and sums of powers. The bounds that hold for an infinite series
are stated for every finite set of indices. -/

open Finset

namespace Real

variable {x p : ℝ} {s : Finset ℕ} {f : ℕ → ℝ} {m n : ℕ}

/-! ## Telescoping -/

theorem sum_Ioc_le_sub (F : ℕ → ℝ) (hmn : m ≤ n) (h : ∀ i, m ≤ i → f (i + 1) ≤ F (i + 1) - F i) :
    ∑ i ∈ Ioc m n, f i ≤ F n - F m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [sum_Ioc_succ_top hmn]; linarith [h n hmn]

theorem sub_le_sum_Ioc (F : ℕ → ℝ) (hmn : m ≤ n) (h : ∀ i, m ≤ i → F (i + 1) - F i ≤ f (i + 1)) :
    F n - F m ≤ ∑ i ∈ Ioc m n, f i := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [sum_Ioc_succ_top hmn]; linarith [h n hmn]

/-- A bound on all the partial sums from `m` on holds for every finite set of indices from `m` on. -/
theorem sum_le_of_sum_range_add_le {c : ℝ} (hs : ∀ i ∈ s, m ≤ i) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ n, ∑ i ∈ range n, f (m + i) ≤ c) : ∑ i ∈ s, f i ≤ c :=
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ Ico m (s.sup id + 1), f i := sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_Ico.2 ⟨hs i hi, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩) fun i _ _ => h0 i
    _ ≤ c := by rw [sum_Ico_eq_sum_range]; exact h _

private theorem Icc_one (n : ℕ) : Icc 1 n = Ioc 0 n := by ext; simp only [mem_Icc, mem_Ioc]; omega

/-! ## Geometric sums -/

theorem sum_pow_le_pow_div_one_sub (h0 : 0 ≤ x) (h1 : x < 1) (hs : ∀ i ∈ s, m ≤ i) : ∑ i ∈ s, x ^ i ≤ x ^ m / (1 - x) :=
  sum_le_of_sum_range_add_le hs (pow_nonneg h0) fun n => by
    simpa only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] using geom_sum_Ico_le_of_lt_one (m := m) (n := m + n) h0 h1

theorem sum_pow_le_inv_one_sub (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) : ∑ i ∈ s, x ^ i ≤ (1 - x)⁻¹ := by
  simpa using sum_pow_le_pow_div_one_sub (s := s) h0 h1 fun i _ => i.zero_le

theorem sum_pow_le_two_mul_pow (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (hs : ∀ i ∈ s, m ≤ i) : ∑ i ∈ s, x ^ i ≤ 2 * x ^ m :=
  (sum_pow_le_pow_div_one_sub h0 (by linarith) hs).trans
    ((div_le_iff₀ (by linarith)).2 (by linarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 m)]))

/-- A sum whose terms at least double is at most twice its last term. -/
theorem sum_range_pow_le_two_mul_pow (hx : 2 ≤ x) (n : ℕ) : ∑ i ∈ range (n + 1), x ^ i ≤ 2 * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]; linarith [mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_two.trans hx) n)]

/-- The ratio test. -/
theorem sum_le_of_ratio_le (h0 : 0 ≤ x) (h1 : x < 1) (hm : 0 ≤ f m) (h : ∀ i, m ≤ i → i < n → f (i + 1) ≤ x * f i) :
    ∑ i ∈ Icc m n, f i ≤ f m / (1 - x) := by
  have key (j : ℕ) (hj : m + j ≤ n) : f (m + j) ≤ f m * x ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← add_assoc]
      linarith [h (m + j) (by omega) hj, mul_le_mul_of_nonneg_left (ih (by omega)) h0]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, div_eq_mul_inv]
  refine (sum_le_sum fun j hj => key j (by rw [mem_range] at hj; omega)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pow_le_inv_one_sub h0 h1 _) hm

/-- The negative binomial series. -/
theorem sum_add_choose_mul_pow_le (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, (i + k).choose k * x ^ i ≤ 1 / (1 - x) ^ (k + 1) :=
  sum_le_hasSum s (fun _ _ => by positivity) (hasSum_choose_mul_geometric_of_norm_lt_one k ((norm_of_nonneg h0).trans_lt h1))

theorem sum_natCast_mul_pow_le (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) : ∑ i ∈ s, i * x ^ i ≤ x / (1 - x) ^ 2 :=
  sum_le_hasSum s (fun _ _ => by positivity) (hasSum_coe_mul_geometric_of_norm_lt_one ((norm_of_nonneg h0).trans_lt h1))

/-- The tail of the exponential series. -/
theorem sum_pow_div_factorial_le (h0 : 0 ≤ x) (hs : ∀ i ∈ s, m ≤ i) :
    ∑ i ∈ s, x ^ i / i.factorial ≤ x ^ m / m.factorial * exp x := by
  refine sum_le_of_sum_range_add_le hs (fun _ => by positivity) fun n => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg h0 n) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, pow_add]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m i))

/-! ## Harmonic sums -/

theorem sum_Ioc_inv_le_log_sub_log (hm : 0 < m) (hmn : m ≤ n) : ∑ i ∈ Ioc m n, (i : ℝ)⁻¹ ≤ log n - log m :=
  sum_Ioc_le_sub (fun i => log i) hmn fun i hi => by
    simpa using le_log_sub_log (x := i) (y := i + 1) (Nat.cast_pos.2 (by omega)) (by positivity)

theorem log_sub_log_le_sum_Ioc_inv (hmn : m ≤ n) : log (n + 1) - log (m + 1) ≤ ∑ i ∈ Ioc m n, (i : ℝ)⁻¹ :=
  sub_le_sum_Ioc (fun i => log (i + 1)) hmn fun i _ => by
    simpa using log_sub_log_le (x := i + 1) (y := i + 1 + 1) (by positivity) (by positivity)

theorem log_add_one_le_sum_Icc_inv (n : ℕ) : log (n + 1) ≤ ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := by
  simpa [Icc_one] using log_sub_log_le_sum_Ioc_inv n.zero_le

theorem sum_Icc_inv_le_one_add_log (n : ℕ) : ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ ≤ 1 + log n := by
  simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n

theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i + 1) := by
  simp only [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_comm 1]

theorem log_add_one_le_sum_range_inv (n : ℕ) : log (n + 1) ≤ ∑ i ∈ range n, (i + 1 : ℝ)⁻¹ := by
  simpa only [sum_Icc_one_eq_sum_range, Nat.cast_add_one] using log_add_one_le_sum_Icc_inv n

theorem sum_range_inv_le_one_add_log (n : ℕ) : ∑ i ∈ range n, (i + 1 : ℝ)⁻¹ ≤ 1 + log n := by
  simpa only [sum_Icc_one_eq_sum_range, Nat.cast_add_one] using sum_Icc_inv_le_one_add_log n

/-! ## Sums of powers -/

private theorem scale_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (p : ℝ) :
    y ^ p - (x ^ p + p * x ^ (p - 1) * (y - x)) = x ^ p * ((y / x) ^ p - (1 + p * (y / x - 1))) := by
  have := rpow_pos_of_pos hx p
  rw [div_rpow hy hx.le, rpow_sub_one hx.ne']
  field_simp

/-- For `p ≥ 1`, the function `x ^ p` lies above its tangents. -/
theorem tangent_le_rpow {y : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hy : 0 ≤ y) : x ^ p + p * x ^ (p - 1) * (y - x) ≤ y ^ p := by
  have := one_add_mul_self_le_rpow_one_add (s := y / x - 1) (by linarith [div_nonneg hy hx.le]) hp
  rw [add_sub_cancel] at this
  rw [← sub_nonneg, scale_tangent hx hy]
  exact mul_nonneg (rpow_nonneg hx.le p) (sub_nonneg.2 this)

theorem tangent_le_rpow_of_nonpos {y : ℝ} (hp : p ≤ 0) (hx : 0 < x) (hy : 0 < y) :
    x ^ p + p * x ^ (p - 1) * (y - x) ≤ y ^ p := by
  rw [← sub_nonneg, scale_tangent hx hy.le, rpow_def_of_pos (div_pos hy hx)]
  refine mul_nonneg (rpow_nonneg hx.le p) ?_
  linarith [add_one_le_exp (log (y / x) * p), mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos (div_pos hy hx)) hp]

theorem rpow_le_tangent {y : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    y ^ p ≤ x ^ p + p * x ^ (p - 1) * (y - x) := by
  have := rpow_one_add_le_one_add_mul_self (s := y / x - 1) (by linarith [div_nonneg hy hx.le]) h0.le h1
  rw [add_sub_cancel] at this
  rw [← sub_nonpos, scale_tangent hx hy]
  exact mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hx.le p) (sub_nonpos.2 this)

theorem sum_range_pow_le (n k : ℕ) : ∑ i ∈ range n, (i : ℝ) ^ k ≤ (n : ℝ) ^ (k + 1) / (k + 1) := by
  rw [le_div_iff₀ (by positivity)]
  induction n with
  | zero => simp
  | succ n ih =>
    have := mul_le_pow_sub_pow (y := n + 1) n.cast_nonneg (by linarith) (k + 1)
    rw [Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel_left] at this
    rw [sum_range_succ, Nat.cast_add_one]
    linarith

theorem le_sum_Icc_rpow (hp : 0 ≤ p) (n : ℕ) : (n : ℝ) ^ (p + 1) / (p + 1) ≤ ∑ i ∈ Icc 1 n, (i : ℝ) ^ p := by
  have h1 : 0 < p + 1 := by linarith
  rw [Icc_one]
  refine le_trans (by simp [h1.ne']) (sub_le_sum_Ioc (fun i => (i : ℝ) ^ (p + 1) / (p + 1)) n.zero_le fun i _ => ?_)
  have := tangent_le_rpow (p := p + 1) (x := i + 1) (by linarith) (by positivity) i.cast_nonneg
  rw [add_sub_cancel_right] at this
  simp only [← sub_div, div_le_iff₀ h1, Nat.cast_add_one]
  linarith

/-- For `p < 1`, the sum of `i ^ -p` is at most the integral. -/
theorem sum_Icc_rpow_neg_le (h0 : 0 ≤ p) (h1 : p < 1) (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i : ℝ) ^ (-p) ≤ (n : ℝ) ^ (1 - p) / (1 - p) := by
  have h : 0 < 1 - p := by linarith
  rw [Icc_one]
  refine (sum_Ioc_le_sub (fun i => (i : ℝ) ^ (1 - p) / (1 - p)) n.zero_le fun i _ => ?_).trans (by simp [h.ne'])
  have := rpow_le_tangent (x := i + 1) h (by linarith) (by positivity) i.cast_nonneg
  rw [sub_sub_cancel_left] at this
  simp only [← sub_div, le_div_iff₀ h, Nat.cast_add_one]
  linarith

/-- For `p > 1`, the tail of the sum of `i ^ -p` is at most the integral. -/
theorem sum_rpow_neg_le (hp : 1 < p) (hm : 0 < m) (hs : ∀ i ∈ s, m < i) :
    ∑ i ∈ s, (i : ℝ) ^ (-p) ≤ (m : ℝ) ^ (1 - p) / (p - 1) := by
  have h : 0 < p - 1 := by linarith
  refine (sum_le_sum_of_subset_of_nonneg (t := Ioc m (m + s.sup id))
    (fun i hi => mem_Ioc.2 ⟨hs i hi, (le_sup (f := id) hi).trans (Nat.le_add_left _ _)⟩)
    fun i _ _ => rpow_nonneg i.cast_nonneg _).trans ?_
  refine (sum_Ioc_le_sub (fun i => -(i : ℝ) ^ (1 - p) / (p - 1)) (Nat.le_add_right _ _) fun i hi => ?_).trans ?_
  · have := tangent_le_rpow_of_nonpos (p := 1 - p) (x := i + 1) (y := i) (by linarith) (by positivity)
      (Nat.cast_pos.2 (by omega))
    rw [sub_sub_cancel_left] at this
    simp only [← sub_div, le_div_iff₀ h, Nat.cast_add_one]
    linarith
  · simp only [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [rpow_nonneg (m + s.sup id).cast_nonneg (1 - p)]) h.le

theorem sum_inv_sq_le_inv (hm : 0 < m) (hs : ∀ i ∈ s, m < i) : ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ := by
  have := sum_rpow_neg_le one_lt_two hm hs
  rw [show (1 - 2 : ℝ) = -1 by norm_num, show (2 - 1 : ℝ) = 1 by norm_num, div_one, rpow_neg_one] at this
  simpa only [rpow_neg (Nat.cast_nonneg _), rpow_two] using this

theorem sum_inv_sq_le_two (s : Finset ℕ) : ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h1 := sum_inv_sq_le_inv (s := s.filter (1 < ·)) one_pos fun i hi => (mem_filter.1 hi).2
  have h2 : ∑ i ∈ s.filter (¬1 < ·), ((i : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ range 2, ((i : ℝ) ^ 2)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (by have := (mem_filter.1 hi).2; omega))
      fun _ _ _ => by positivity
  rw [← sum_filter_add_sum_filter_not s (1 < ·)]
  exact (add_le_add h1 h2).trans (by norm_num [sum_range_succ])

theorem sum_Icc_inv_sqrt_le (n : ℕ) : ∑ i ∈ Icc 1 n, (√i)⁻¹ ≤ 2 * √n := by
  have := sum_Icc_rpow_neg_le (p := 1 / 2) (by norm_num) (by norm_num) n
  simp only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, rpow_neg (Nat.cast_nonneg _), ← sqrt_eq_rpow] at this
  linarith

theorem sum_range_natCast (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_natCast_sq (n : ℕ) : ∑ i ∈ range n, (i : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

end Real
