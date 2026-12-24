import Shared.LinearAlgebra.Markov
import Shared.LinearAlgebra.MeanValue
import Shared.Probability.Concentration.Binomial

/-!
# From coin tosses to a fixed number of heads (Lemma 9.3)

The bound on planted collisions applies when a coin decides at each position whether it receives a random value. In a
hybrid, the number of such positions is fixed. The two cases are alike, because a polynomial of degree well below `√n` is
close to its mean over a binomial distribution, which is its Bernstein polynomial. We use only the first derivative, and get
a weaker error than the paper does. It suffices.
-/

noncomputable section
namespace CollisionMemory
open Polynomial
variable {p q : ℝ[X]} {k n : ℕ} {m x η : ℝ}

/-- A bounded polynomial varies slowly: by Bernstein's inequality in the middle, and by Markov's near the ends. -/
theorem varies_slowly (degree : p.natDegree ≤ k) (bounded : ∀ y ∈ Set.Icc (-1) 1, |p.eval y| ≤ m) {u : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (hu : u ∈ Set.Icc (-1) 1) :
    (1 - x ^ 2) * |p.eval u - p.eval x| ≤ m * ((1 - x ^ 2) / 100 + 50 * k ^ 2 * (u - x) ^ 2) := by
  obtain ⟨t, between, slope⟩ := exists_sub_eq_mul_of_hasDerivAt (f := fun y => p.eval y)
    (f' := fun y => (derivative p).eval y) (a := x) (b := u) fun y _ => p.hasDerivAt y
  have ht : t ∈ Set.Icc (-1) 1 := Set.uIcc_subset_Icc hx hu between
  have near : |t - x| ≤ |u - x| := Set.abs_sub_left_of_mem_uIcc between
  have inside {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) : 0 ≤ 1 - y ^ 2 := by
    linarith [mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hy.2)]
  have m0 : 0 ≤ m := (abs_nonneg _).trans (bounded x hx)
  have v0 := inside hx
  have move : t ^ 2 - x ^ 2 ≤ 2 * |u - x| :=
    calc t ^ 2 - x ^ 2 ≤ |t + x| * |t - x| := by rw [← abs_mul]; exact le_trans (by linarith) (le_abs_self _)
      _ ≤ _ := mul_le_mul (abs_le.2 ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩) near (abs_nonneg _) (by norm_num)
  rw [show p.eval u - p.eval x = _ from slope, abs_mul, ← sq_abs (u - x)]
  have δ0 := abs_nonneg (u - x)
  have s0 := abs_nonneg ((derivative p).eval t)
  have markov := markov_inequality degree bounded ht
  have bernstein := pow_le_pow_left₀ (by positivity) (bernstein_inequality degree bounded ht) 2
  rw [mul_pow, Real.sq_sqrt (inside ht)] at bernstein
  generalize |u - x| = δ at *
  generalize |(derivative p).eval t| = s at *
  rcases le_total (1 - x ^ 2) (4 * δ) with far | close
  · have := mul_le_mul far (mul_le_mul_of_nonneg_right markov δ0) (by positivity) (by positivity)
    linarith [mul_nonneg m0 v0, show 0 ≤ m * (k * δ) ^ 2 by positivity]
  · have half : (1 - x ^ 2) * s ^ 2 ≤ 2 * (k * m) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (show 1 - x ^ 2 ≤ 2 * (1 - t ^ 2) by linarith) (sq_nonneg s)]
    generalize 1 - x ^ 2 = v at *
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_right half (mul_nonneg v0 (sq_nonneg δ)), sq_nonneg (m * (v / 100 - 50 * k ^ 2 * δ ^ 2))]

/-- So it is close to its mean over any point with the variance of a binomial distribution. -/
theorem abs_ex_eval_sub_le (degree : p.natDegree ≤ k) (bounded : ∀ y ∈ Set.Icc (-1) 1, |p.eval y| ≤ m)
    (hx : x ∈ Set.Icc (-1) 1) (μ : Law ℕ) {u : ℕ → ℝ} (hu : ∀ z ∈ μ.support, u z ∈ Set.Icc (-1) 1)
    (variance : μ.ex (fun z => (u z - x) ^ 2) = (1 - x ^ 2) / n) :
    |μ.ex (fun z => p.eval (u z)) - p.eval x| ≤ m * (1 / 100 + 50 * (k ^ 2 / n)) := by
  have m0 : 0 ≤ m := (abs_nonneg _).trans (bounded x hx)
  have v0 : 0 ≤ 1 - x ^ 2 := by linarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]
  rcases v0.eq_or_lt with zero | pos
  · rw [← zero, zero_div, μ.ex_eq_zero_iff fun _ => sq_nonneg _] at variance
    rw [μ.ex_congr_support (ψ := fun _ => p.eval x) fun z hz => by
      rw [sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (variance z hz))], Law.ex_const, sub_self, abs_zero]
    positivity
  have mean := μ.ex_mono_support fun z hz => varies_slowly degree bounded hx (hu z hz)
  simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const, variance] at mean
  have jensen := μ.abs_ex_le fun z => p.eval (u z) - p.eval x
  rw [Law.ex_sub, Law.ex_const] at jensen
  exact jensen.trans (le_of_mul_le_mul_left (mean.trans_eq (by ring)) pos)

/-- A bound on the Bernstein polynomial at the integers is a bound on the polynomial there. -/
theorem abs_eval_le_of_binomial (degree : q.natDegree ≤ k) (large : 10000 * k ^ 2 < n)
    (small : ∀ e ≤ n, |(binomial n (e / n)).ex fun z => q.eval (z : ℝ)| ≤ η) {r : ℕ} (hr : r ≤ n) :
    |q.eval (r : ℝ)| ≤ 11 / 10 * η := by
  obtain ⟨e, he, largest⟩ := (Finset.range (n + 1)).exists_max_image (fun i : ℕ => |q.eval (i : ℝ)|) ⟨0, by simp⟩
  replace he : e ≤ n := Finset.mem_range_succ_iff.1 he
  replace largest (i : ℕ) (hi : i ≤ n) := largest i (Finset.mem_range_succ_iff.2 hi)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have large' : 10000 * (k : ℝ) ^ 2 < n := by exact_mod_cast large
  have m0 := abs_nonneg (q.eval (e : ℝ))
  have unit {z : ℕ} (hz : z ≤ n) : 0 ≤ (z / n : ℝ) ∧ (z / n : ℝ) ≤ 1 := ⟨by positivity, (div_le_one n0).2 (Nat.cast_le.2 hz)⟩
  have scaled {z : ℕ} (hz : z ≤ n) : 2 * (z / n : ℝ) - 1 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(unit hz).1], by linarith [(unit hz).2]⟩
  obtain ⟨p, low, value⟩ : ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ y, p.eval y = q.eval (n / 2 * y + n / 2) :=
    ⟨q.comp (C (n / 2 : ℝ) * X + C (n / 2 : ℝ)),
      natDegree_comp_le.trans ((Nat.mul_le_mul degree natDegree_linear_le).trans_eq (mul_one k)), fun y => by simp⟩
  have bounded (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : |p.eval y| ≤ 2 * |q.eval (e : ℝ)| := by
    rw [value]
    refine (abs_eval_le_of_bounded_on_integers degree largest (by omega) ⟨?_, ?_⟩).trans ?_
    · linarith [mul_le_mul_of_nonneg_left hy.1 n0.le]
    · linarith [mul_le_mul_of_nonneg_left hy.2 n0.le]
    · rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left (show 2 * (k : ℝ) ^ 2 ≤ n by linarith) m0]
  have variance := variance_binomial (unit he).1 (unit he).2 n
  rw [Law.variance, ex_binomial_cast (unit he).1 (unit he).2] at variance
  have close := abs_ex_eval_sub_le (n := n) low bounded (scaled he) (binomial n (e / n)) (u := fun z => 2 * (z / n : ℝ) - 1)
    (fun z hz => scaled (le_of_mem_support_binomial hz)) (by
      rw [Law.ex_congr _ (ψ := fun z : ℕ => 4 / (n : ℝ) ^ 2 * ((z : ℝ) - n * (e / n)) ^ 2) fun z => by field_simp; ring,
        Law.ex_const_mul, variance]
      field_simp
      ring)
  have back (z : ℝ) : p.eval (2 * (z / n) - 1) = q.eval z := by rw [value]; congr 1; field_simp; ring
  simp only [back] at close
  have ratio : (k : ℝ) ^ 2 / n ≤ 1 / 10000 := by rw [div_le_iff₀ n0]; linarith
  rw [abs_sub_comm] at close
  linarith [largest r hr, small e he, mul_le_mul_of_nonneg_left ratio m0,
    abs_sub_abs_le_abs_sub (q.eval (e : ℝ)) ((binomial n (e / n)).ex fun z => q.eval (z : ℝ))]

/-- The form in which it is used. The coin for one more position is known to show heads, which accounts for the factor `e`. -/
theorem abs_le_of_binomial {d : ℕ → ℝ} (degree : q.natDegree ≤ k) (values : ∀ r ≤ n, q.eval (r : ℝ) = d r)
    (large : 10000 * (1 + k) ^ 2 ≤ n) (small : ∀ e ≤ n + 1, |e * (binomial n (e / (n + 1 : ℕ))).ex d| ≤ η)
    {r : ℕ} (hr : r ≤ n) : (r + 1) * |d r| ≤ 11 / 10 * η := by
  obtain ⟨p, low, zero, value⟩ :
      ∃ p : ℝ[X], p.natDegree ≤ 1 + k ∧ p.eval 0 = 0 ∧ ∀ z ≤ n, p.eval ((z + 1 : ℕ) : ℝ) = (z + 1) * d z :=
    ⟨X * q.comp (X - C 1), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_comp_le.trans (by rwa [natDegree_X_sub_C, mul_one]))), by simp, fun z hz => by simp [values z hz]⟩
  rw [← abs_of_nonneg (show (0 : ℝ) ≤ r + 1 by positivity), ← abs_mul, ← value r hr]
  refine abs_eval_le_of_binomial low (Nat.lt_succ_of_le large) (fun e he => le_of_eq_of_le (congrArg _ ?_) (small e he))
    (Nat.succ_le_succ hr)
  have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have x0 : 0 ≤ (e / (n + 1 : ℕ) : ℝ) := by positivity
  have x1 : (e / (n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one n0).2 (Nat.cast_le.2 he)
  have mean : (e : ℝ) = e / (n + 1 : ℕ) * (n + 1 : ℕ) := (div_mul_cancel₀ _ n0.ne').symm
  change (binomial (n + 1) (e / (n + 1 : ℕ))).ex _ = _
  generalize (e / (n + 1 : ℕ) : ℝ) = x at *
  rw [ex_binomial x0 x1, ex_binomial x0 x1, Finset.sum_range_succ', Nat.cast_zero, zero, mul_zero, add_zero, mean,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have choose : ((n + 1) * n.choose z : ℝ) = (n + 1).choose (z + 1) * (z + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n z
  rw [value z (Finset.mem_range_succ_iff.1 hz), Nat.add_sub_add_right, Nat.cast_succ]
  linear_combination (-(x ^ (z + 1) * (1 - x) ^ (n - z) * d z)) * choose

end CollisionMemory
