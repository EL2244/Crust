import Shared.LinearAlgebra.Taylor

/-! # A square from squared sines

Amplitude amplification turns a probability sin² ϑ into sin² (m ϑ). To get back from the amplified probabilities to the
original one we write x² as a combination of the sin² (n x) with n odd. The paper uses an infinite Fourier series. Eight terms
are accurate enough, and their error is bounded here by a Taylor polynomial, interval by interval. -/

namespace EKEX.Wave
open Finset Real

/-! ## Bounding a polynomial on an interval -/

noncomputable def value (p : List ℚ) (z : ℝ) : ℝ := p.foldr (fun (c : ℚ) s => c + z * s) 0

@[simp] theorem value_nil (z : ℝ) : value [] z = 0 := rfl
@[simp] theorem value_cons (c : ℚ) (p : List ℚ) (z : ℝ) : value (c :: p) z = c + z * value p z := rfl

theorem value_range (n : ℕ) (f : ℕ → ℚ) (z : ℝ) : value ((List.range n).map f) z = ∑ k ∈ range n, f k * z ^ k := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, value_cons, ih, sum_range_succ', mul_sum, add_comm]
    simp only [Function.comp, pow_succ, pow_zero, mul_one]
    exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)

/-- The polynomial c + (u + v t) q(t). -/
def mulAdd (u v c : ℚ) : List ℚ → List ℚ
  | [] => [c]
  | b :: q => (c + u * b) :: mulAdd u v (v * b) q

theorem value_mulAdd (u v c : ℚ) (q : List ℚ) (t : ℝ) : value (mulAdd u v c q) t = c + (u + v * t) * value q t := by
  induction q generalizing c with
  | nil => simp [mulAdd]
  | cons b q ih => simp only [mulAdd, value_cons, ih]; push_cast; ring

/-- The sum of the absolute values of the coefficients of p(u + v t). -/
def bound (p : List ℚ) (u v : ℚ) : ℚ := (p.foldr (mulAdd u v) []).foldr (fun c s => |c| + s) 0

theorem abs_value_le (p : List ℚ) (u v : ℚ) {t : ℝ} (ht : |t| ≤ 1) : |value p (u + v * t)| ≤ bound p u v := by
  have moved : value p (u + v * t) = value (p.foldr (mulAdd u v) []) t := by
    induction p with
    | nil => rfl
    | cons c p ih => rw [List.foldr_cons, value_mulAdd, value_cons, ih]
  rw [moved, bound]
  induction p.foldr (mulAdd u v) [] with
  | nil => simp
  | cons c q ih =>
    rw [value_cons, List.foldr_cons, Rat.cast_add, Rat.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

/-- The bound is at most `ε` between any two consecutive points. -/
def boundedAlong (p : List ℚ) (ε : ℚ) : ℚ → List ℚ → Bool
  | _, [] => true
  | a, b :: later => decide (a < b) && decide (bound p ((a + b) / 2) ((b - a) / 2) ≤ ε) && boundedAlong p ε b later

theorem abs_le_of_boundedAlong {p : List ℚ} {ε a : ℚ} {points : List ℚ} (h : boundedAlong p ε a points) {z : ℝ}
    (above : a ≤ z) (below : ∃ b ∈ points, z ≤ b) : |value p z| ≤ ε := by
  induction points generalizing a with
  | nil => simp at below
  | cons b later ih =>
    simp only [boundedAlong, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases here : z ≤ b
    · have wide : (0 : ℝ) < b - a := sub_pos.mpr (Rat.cast_lt.mpr h.1.1)
      have inside : |(2 * z - a - b) / (b - a)| ≤ 1 := by
        rw [abs_div, abs_of_pos wide, div_le_one wide, abs_le]
        constructor <;> linarith
      refine le_trans (le_of_eq ?_) ((abs_value_le p _ _ inside).trans (Rat.cast_le.mpr h.1.2))
      congr 2
      push_cast
      field_simp
      ring
    · exact ih h.2 (not_le.mp here).le (by simpa [here] using below)

/-! ## The cosine -/

theorem abs_cos_sub_le (N : ℕ) (y : ℝ) :
    |cos y - ∑ k ∈ range N, (-y ^ 2) ^ k / (2 * k).factorial| ≤ (y ^ 2) ^ N / (2 * N).factorial := by
  have even (n : ℕ) : ∑ k ∈ range (2 * n), iteratedDeriv k cos 0 / k.factorial * (y - 0) ^ k =
      ∑ k ∈ range n, (-y ^ 2) ^ k / (2 * k).factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, sum_range_succ, sum_range_succ, ih, sum_range_succ, iteratedDeriv_even_cos,
        iteratedDeriv_odd_cos, neg_pow (y ^ 2)]
      simp [pow_mul, div_mul_eq_mul_div]
  have := abs_sub_taylor_le (a := 0) (x := y) (iteratedDeriv · cos) (2 * N)
    (fun k _ t _ => iteratedDeriv_succ (f := cos) ▸ (differentiable_iteratedDeriv_cos k t).hasDerivAt)
    fun t _ => abs_iteratedDeriv_cos_le_one _ t
  rw [even, sub_zero, pow_mul, sq_abs] at this
  exact this.trans_eq (by ring)

/-! ## The combination -/

/-- The coefficient of sin² ((2 j + 1) x). -/
def coefficient (j : ℕ) : ℚ := ([1265546, -44633, 8725, -2717, 1027, -413, 168, -59].getD j 0 : ℤ) / 10 ^ 6

/-- The Taylor coefficients of the error, as a function of x². -/
def error (k : ℕ) : ℚ := (if k = 1 then 1 else 0) +
  ∑ j ∈ range 8, coefficient j / 2 * ((-(4 * j + 2) ^ 2) ^ k / (2 * k).factorial - if k = 0 then 1 else 0)

/-- Near zero, eight squared sines give a square. -/
theorem abs_sq_sub_le {x : ℝ} (small : x ^ 2 ≤ 0.49) :
    |x ^ 2 - ∑ j ∈ range 8, coefficient j * sin ((2 * j + 1) * x) ^ 2| ≤ 0.00003 := by
  have polynomial := abs_le_of_boundedAlong (p := (List.range 32).map error) (ε := 29 / 10 ^ 6) (a := 0) (z := x ^ 2)
    (points := [8, 33, 72, 122, 182, 245, 308, 368, 418, 457, 482, 490].map fun n : ℕ => n / 1000) (by decide +kernel)
    (by simpa using sq_nonneg x) ⟨_, List.mem_map_of_mem (a := 490) (by simp), by push_cast; linarith⟩
  let rest (j : ℕ) : ℝ := cos (2 * ((2 * j + 1) * x)) - ∑ k ∈ range 32, (-(2 * ((2 * j + 1) * x)) ^ 2) ^ k / (2 * k).factorial
  have remainder : |∑ j ∈ range 8, coefficient j / 2 * rest j| ≤
      (∑ j ∈ range 8, |coefficient j / 2| * (((4 * j + 2) ^ 2 * (49 / 100)) ^ 32 / (2 * 32).factorial) : ℚ) := by
    rw [Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have := abs_cos_sub_le 32 (2 * ((2 * j + 1) * x))
    generalize (2 * 32).factorial = big at this ⊢
    push_cast
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (this.trans ?_) (abs_nonneg _)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ _) big.cast_nonneg
    linarith [mul_le_mul_of_nonneg_left small (sq_nonneg (4 * j + 2 : ℝ))]
  replace remainder := remainder.trans (Rat.cast_le.mpr (show _ ≤ (1 / 10 ^ 6 : ℚ) by decide +kernel))
  have series : value ((List.range 32).map error) (x ^ 2) = x ^ 2 + ∑ j ∈ range 8, (coefficient j : ℝ) / 2 *
      (∑ k ∈ range 32, (-(2 * ((2 * j + 1) * x)) ^ 2) ^ k / (2 * k).factorial - 1) := by
    have term (k : ℕ) : error k * (x ^ 2) ^ k = (if k = 1 then x ^ 2 else 0) + ∑ j ∈ range 8, coefficient j / 2 *
        ((-(2 * ((2 * j + 1) * x)) ^ 2) ^ k / (2 * k).factorial - if k = 0 then 1 else 0) := by
      rw [error, Rat.cast_add, Rat.cast_sum, add_mul, sum_mul]
      refine congrArg₂ _ (by split_ifs with h <;> simp [h]) (sum_congr rfl fun j _ => ?_)
      rw [show -(2 * ((2 * j + 1) * x)) ^ 2 = -(4 * j + 2) ^ 2 * x ^ 2 by ring, mul_pow]
      split_ifs with h
      · simp [h]
      · push_cast; ring
    rw [value_range, sum_congr rfl fun k _ => term k, sum_add_distrib, sum_comm]
    simp only [← mul_sum, sum_sub_distrib, sum_ite_eq', mem_range, Nat.reduceLT, ite_true]
  have split : x ^ 2 - ∑ j ∈ range 8, coefficient j * sin ((2 * j + 1) * x) ^ 2 =
      value ((List.range 32).map error) (x ^ 2) + ∑ j ∈ range 8, coefficient j / 2 * rest j := by
    rw [series, add_assoc, ← sum_add_distrib, sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    simp only [rest, sin_sq_eq_half_sub]
    ring
  rw [split]
  exact (abs_add_le _ _).trans ((add_le_add polynomial remainder).trans (by norm_num))

end EKEX.Wave
