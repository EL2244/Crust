import Shared.LinearAlgebra.Chebyshev
import Shared.LinearAlgebra.MeanValue

/-! # Bounded polynomials: the inequalities of Chebyshev, Bernstein and Markov

Everything rests on one comparison: a polynomial that is dominated by another at enough points where the other alternates
in sign stays dominated beyond those points. Comparing with `T n` gives Chebyshev's bound outside `[-1, 1]`, and comparing
with `U n` gives Schur's inequality. Bernstein's inequality is Schur's for the odd part of a trigonometric polynomial, and
Markov's is Schur's applied to Bernstein's. -/

open Set Real

namespace Polynomial

open Chebyshev

variable {p q : ℝ[X]} {n : ℕ} {a b x M : ℝ}

/-- A polynomial of degree at most `n` that weakly alternates in sign at `n + 1` points `t 0 > t 1 > ⋯`, starting with
plus, is nonnegative from `t 0` on, and so are its derivatives. -/
theorem iterate_derivative_nonneg_of_alternating (t : ℕ → ℝ) (hp : p.natDegree ≤ n) (ht : ∀ j < n, t (j + 1) < t j)
    (h : ∀ j ≤ n, 0 ≤ (-1) ^ j * p.eval (t j)) (k : ℕ) (hx : t 0 ≤ x) : 0 ≤ (derivative^[k] p).eval x := by
  induction n generalizing p t k x with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hp] at h ⊢
    cases k with
    | zero => simpa using h 0 le_rfl
    | succ k => simp
  | succ n ih =>
    choose! c hc e using fun j hj => exists_hasDerivAt_eq_slope _ _ (ht j hj)
      (HasDerivAt.continuousOn fun y _ => p.hasDerivAt y) fun y _ => p.hasDerivAt y
    have der (k : ℕ) {y : ℝ} (hy : t 0 ≤ y) : 0 ≤ (derivative^[k] (derivative p)).eval y := by
      refine ih c ((natDegree_derivative_le p).trans (by omega)) (fun j hj => (hc (j + 1) (by omega)).2.trans (hc j (by omega)).1)
        (fun j hj => ?_) k ((hc 0 n.succ_pos).2.le.trans hy)
      rw [e j (by omega), ← mul_div_assoc]
      have next := h (j + 1) (by omega)
      rw [pow_succ] at next
      exact div_nonneg (by linarith [h j (by omega)]) (sub_pos.2 (ht j (by omega))).le
    cases k with
    | zero =>
      exact le_trans (by simpa using h 0 (Nat.zero_le _))
        (le_of_hasDerivAt_nonneg hx (fun y _ => p.hasDerivAt y) fun y hy => der 0 hy.1.le)
    | succ k => exact der k hx

/-- The comparison principle. -/
theorem abs_iterate_derivative_le_of_alternating (t : ℕ → ℝ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (ht : ∀ j < n, t (j + 1) < t j) (h : ∀ j ≤ n, |p.eval (t j)| ≤ M * ((-1) ^ j * q.eval (t j))) (k : ℕ) (hx : t 0 ≤ x) :
    |(derivative^[k] p).eval x| ≤ M * (derivative^[k] q).eval x := by
  have key (s : ℝ) (hs : |s| = 1) : 0 ≤ M * (derivative^[k] q).eval x + s * (derivative^[k] p).eval x := by
    have lin : derivative^[k] (C M * q + C s * p) = C M * derivative^[k] q + C s * derivative^[k] p := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, derivative_add, derivative_C_mul]
    have := iterate_derivative_nonneg_of_alternating (p := C M * q + C s * p) t ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hq) ((natDegree_C_mul_le _ _).trans hp))) ht (fun j hj => ?_) k hx
    · simpa only [lin, eval_add, eval_mul, eval_C] using this
    have := neg_abs_le ((-1) ^ j * s * p.eval (t j))
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, hs] at this
    simp only [eval_add, eval_mul, eval_C]
    linarith [h j hj]
  exact abs_le.2 ⟨by linarith [key 1 abs_one], by linarith [key (-1) (by simp)]⟩

/-- Of the polynomials of degree `n` that are bounded on `[-1, 1]`, the Chebyshev polynomial has the largest derivatives
from `1` on. -/
theorem abs_iterate_derivative_le_chebyshev (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) (k : ℕ) (hx : 1 ≤ x) :
    |(derivative^[k] p).eval x| ≤ M * (derivative^[k] (T ℝ n)).eval x := by
  refine abs_iterate_derivative_le_of_alternating (node n) hp (natDegree_T_le ℝ n) (fun j hj => node_lt hj j.lt_succ_self)
    (fun j hj => ?_) k (node_eq_one.trans_le hx)
  rw [eval_T_real_node (Finset.mem_Iic.2 hj), ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  exact h _ node_mem_Icc

private theorem natDegree_comp_linear_le (hp : p.natDegree ≤ n) (a b : ℝ) : (p.comp (C a * X + C b)).natDegree ≤ n :=
  natDegree_comp_le.trans ((Nat.mul_le_mul hp (show (C a * X + C b).natDegree ≤ 1 by compute_degree)).trans (mul_one n).le)

/-- The extremal property of the Chebyshev polynomial: it grows fastest outside `[-1, 1]`. -/
theorem abs_eval_le_chebyshev (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) (hx : 1 ≤ |x|) :
    |p.eval x| ≤ M * (T ℝ n).eval |x| := by
  rcases le_total 0 x with sign | sign
  · rw [abs_of_nonneg sign] at hx ⊢
    exact abs_iterate_derivative_le_chebyshev hp h 0 hx
  · rw [abs_of_nonpos sign] at hx ⊢
    simpa using abs_iterate_derivative_le_chebyshev (M := M) (natDegree_comp_linear_le hp (-1) 0)
      (fun y hy => by simpa using h (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩) 0 hx

/-- Schur's inequality. -/
theorem abs_eval_le_of_abs_sin_mul_le (hp : p.natDegree ≤ n) (h : ∀ θ, |sin θ * p.eval (cos θ)| ≤ M) (hx : x ∈ Icc (-1) 1) :
    |p.eval x| ≤ (n + 1) * M := by
  wlog pos : 0 ≤ x generalizing p x
  · simpa using this (x := -x) (natDegree_comp_linear_le hp (-1) 0) (fun θ => by simpa using h (π - θ))
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  -- the zeros of `T (n + 1)` are the `cos (θ j)`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ j, θ j = (π / 2 + j * π) / (n + 1) := ⟨_, fun _ => rfl⟩
  have θpos (j : ℕ) : 0 < θ j := by rw [hθ]; positivity
  have θlt (j : ℕ) (hj : j ≤ n) : θ j < π := by
    rw [hθ, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hj) pi_pos.le, pi_pos]
  have sinpos (j : ℕ) (hj : j ≤ n) := sin_pos_of_pos_of_lt_pi (θpos j) (θlt j hj)
  have val (j : ℕ) : (-1) ^ j * (U ℝ n).eval (cos (θ j)) * sin (θ j) = 1 := by
    rw [mul_assoc, U_real_cos, Int.cast_natCast, hθ, mul_div_cancel₀ _ (by positivity), sin_add_nat_mul_pi, sin_pi_div_two,
      mul_one, ← mul_pow]
    simp
  have bound (j : ℕ) (hj : j ≤ n) (φ : ℝ) (le : sin (θ j) ≤ sin φ) :
      |p.eval (cos φ)| ≤ M * ((-1) ^ j * (U ℝ n).eval (cos (θ j))) := by
    refine le_of_mul_le_mul_right ?_ (sinpos j hj)
    rw [mul_assoc M, val, mul_one, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le.trans (le_abs_self _)) (abs_nonneg _)).trans (abs_mul (sin φ) _ ▸ h φ)
  have top {y : ℝ} (hy : |y| ≤ 1) : M * (U ℝ n).eval y ≤ (n + 1) * M :=
    (mul_le_mul_of_nonneg_left (abs_le.1 (abs_eval_U_real_le n hy)).2 hM).trans_eq (mul_comm _ _)
  rcases le_total (cos (θ 0)) x with outer | inner
  · refine (abs_iterate_derivative_le_of_alternating (fun j => cos (θ j)) hp (natDegree_U_le ℝ n) (fun j hj => ?_)
      (fun j hj => bound j hj _ le_rfl) 0 outer).trans (top (abs_le.2 hx))
    refine cos_lt_cos_of_nonneg_of_le_pi (θpos j).le (θlt _ hj).le ?_
    rw [hθ, hθ]
    exact div_lt_div_of_pos_right (by push_cast; linarith [pi_pos]) (by positivity)
  · have := bound 0 n.zero_le (arccos x) (by
      rw [sin_arccos]
      exact le_sqrt_of_sq_le (by linarith [sin_sq_add_cos_sq (θ 0), pow_le_pow_left₀ pos inner 2]))
    rw [cos_arccos hx.1 hx.2, pow_zero, one_mul] at this
    exact this.trans (top (abs_cos_le_one _))

/-! ## Bernstein's inequality -/

/-- `f` is a trigonometric polynomial of degree at most `n`. -/
private def IsTrig (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], (∀ i > n, P.coeff i = 0) ∧ (∀ i ≥ n, Q.coeff i = 0) ∧ ∀ θ, f θ = P.eval (cos θ) + sin θ * Q.eval (cos θ)

private theorem IsTrig.sum {s : Finset ℕ} {f : ℕ → ℝ → ℝ} (h : ∀ k ∈ s, k ≤ n ∧ IsTrig k (f k)) :
    IsTrig n fun θ => ∑ k ∈ s, f k θ := by
  choose! le P Q hP hQ e using h
  refine ⟨∑ k ∈ s, P k, ∑ k ∈ s, Q k, fun i hi => ?_, fun i hi => ?_, fun θ => ?_⟩
  · rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun k hk => hP k hk i ((le k hk).trans_lt hi)
  · rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun k hk => hQ k hk i ((le k hk).trans hi)
  · rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => e k hk θ

private theorem isTrig_pow (c a b : ℝ) (k : ℕ) : IsTrig k fun θ => c * (a * cos θ + b * sin θ) ^ k := by
  induction k with
  | zero => exact ⟨C c, 0, fun i hi => by simp [coeff_C, hi.ne'], by simp, by simp⟩
  | succ k ih =>
    obtain ⟨P, Q, hP, hQ, e⟩ := ih
    refine ⟨C a * (X * P) + C b * (Q - X * (X * Q)), C a * (X * Q) + C b * P, fun i hi => ?_, fun i hi => ?_, fun θ => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
      simp [hP (i + 1) (by omega), hQ i (by omega), hQ (i + 1 + 1) (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [hP (i + 1) (by omega), hQ i (by omega)]
    · simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
      linear_combination (a * cos θ + b * sin θ) * e θ + b * Q.eval (cos θ) * sin_sq_add_cos_sq θ

private theorem isTrig_cos_add_sin (a b : ℝ) : ∀ k : ℕ, IsTrig k fun θ => a * cos (k * θ) + b * sin (k * θ)
  | 0 => by simpa using isTrig_pow a 0 0 0
  | k + 1 => ⟨C a * T ℝ (k + 1 : ℕ), C b * U ℝ k,
      fun _ hi => coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le _ _).trans (natDegree_T_le ℝ _)).trans_lt hi),
      fun _ hi => coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le _ _).trans (natDegree_U_le ℝ _)).trans_lt hi),
      fun θ => by
        have := U_real_cos θ k
        simp only [eval_mul, eval_C, T_real_cos]
        push_cast at this ⊢
        linear_combination -b * this⟩

private theorem IsTrig.abs_deriv_le {f : ℝ → ℝ} {d : ℝ} (hf : IsTrig n f) (h : ∀ θ, |f θ| ≤ M) (hd : HasDerivAt f d 0) :
    |d| ≤ n * M := by
  obtain ⟨P, Q, -, hQ, e⟩ := hf
  obtain rfl : d = Q.eval 1 := hd.unique (by rw [_root_.funext e]; differentiate; simp)
  cases n with
  | zero => simp [show Q = 0 from ext fun i => hQ i i.zero_le]
  | succ n =>
    rw [Nat.cast_succ]
    refine abs_eval_le_of_abs_sin_mul_le (natDegree_le_iff_coeff_eq_zero.2 hQ) (fun θ => ?_) ⟨by norm_num, le_rfl⟩
    have h₁ := abs_le.1 (h θ)
    have h₂ := abs_le.1 (h (-θ))
    rw [e] at h₁ h₂
    rw [cos_neg, sin_neg] at h₂
    exact abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- Bernstein's inequality: a trigonometric polynomial of degree `n` bounded by `M` has slope at most `n * M`. -/
theorem _root_.Real.bernstein_trigonometric {f : ℝ → ℝ} {d : ℝ} (a b : ℕ → ℝ)
    (hf : ∀ θ, f θ = ∑ k ∈ Finset.range (n + 1), (a k * cos (k * θ) + b k * sin (k * θ))) (h : ∀ θ, |f θ| ≤ M)
    (hd : HasDerivAt f d x) : |d| ≤ n * M := by
  have trig := IsTrig.sum (n := n) (s := Finset.range (n + 1)) fun k hk => ⟨Nat.le_of_lt_succ (Finset.mem_range.1 hk),
    isTrig_cos_add_sin (a k * cos (k * x) + b k * sin (k * x)) (b k * cos (k * x) - a k * sin (k * x)) k⟩
  refine IsTrig.abs_deriv_le (f := fun θ => f (x + θ)) (Eq.subst (_root_.funext fun θ => ?_) trig) (fun _ => h _)
    (.comp_const_add x 0 (by rwa [add_zero]))
  rw [hf]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_add (k : ℝ), cos_add, sin_add]; ring

private theorem abs_sin_mul_derivative_le (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) (θ : ℝ) :
    |sin θ * (derivative p).eval (cos θ)| ≤ n * M := by
  refine IsTrig.abs_deriv_le (f := fun φ => p.eval (cos θ * cos φ + sin θ * sin φ)) ?_ (fun φ => ?_)
    (by differentiate; simp [mul_comm])
  · simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    exact .sum fun k hk => ⟨Nat.le_of_lt_succ (Finset.mem_range.1 hk), isTrig_pow _ _ _ k⟩
  · rw [← cos_sub]
    exact h _ ⟨neg_one_le_cos _, cos_le_one _⟩

/-- Bernstein's inequality for a polynomial that is bounded on `[-1, 1]`. -/
theorem bernstein_inequality (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) (hx : x ∈ Icc (-1) 1) :
    √(1 - x ^ 2) * |(derivative p).eval x| ≤ n * M := by
  simpa only [sin_arccos, cos_arccos hx.1 hx.2, abs_mul, abs_of_nonneg (sqrt_nonneg _)] using
    abs_sin_mul_derivative_le hp h (arccos x)

/-! ## Markov's inequality -/

/-- Markov's inequality: a polynomial of degree `n` bounded by `M` on `[-1, 1]` has slope at most `n ^ 2 * M` there. -/
theorem markov_inequality (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc (-1) 1, |p.eval y| ≤ M) (hx : x ∈ Icc (-1) 1) :
    |(derivative p).eval x| ≤ n ^ 2 * M := by
  cases n with
  | zero => simp [derivative_of_natDegree_zero (Nat.le_zero.1 hp)]
  | succ n =>
    exact (abs_eval_le_of_abs_sin_mul_le (n := n) ((natDegree_derivative_le p).trans (by omega))
      (abs_sin_mul_derivative_le hp h) hx).trans_eq (by push_cast; ring)

/-- Markov's inequality for a polynomial that maps `[a, b]` into `[l, u]`. -/
theorem markov_inequality_Icc {l u : ℝ} (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc a b, p.eval y ∈ Icc l u) (hx : x ∈ Icc a b) :
    |(derivative p).eval x| * (b - a) ≤ n ^ 2 * (u - l) := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · rw [sub_self, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 ((h x hx).1.trans (h x hx).2))
  have hr : 0 < (b - a) / 2 := by linarith
  have := markov_inequality (p := p.comp (C ((b - a) / 2) * X + C ((a + b) / 2)) - C ((l + u) / 2)) (n := n) (M := (u - l) / 2)
    (x := (x - (a + b) / 2) / ((b - a) / 2)) ((natDegree_sub_le _ _).trans (max_le (natDegree_comp_linear_le hp _ _) (by simp)))
    (fun y hy => ?_) ⟨(le_div_iff₀ hr).2 (by linarith [hx.1]), (div_le_iff₀ hr).2 (by linarith [hx.2])⟩
  · simp only [derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add, derivative_C_mul_X, add_zero, eval_mul,
      eval_C, eval_comp, eval_add, eval_X, mul_div_cancel₀ _ hr.ne', sub_add_cancel, abs_mul, abs_of_pos hr] at this
    linarith
  have := h ((b - a) / 2 * y + (a + b) / 2)
    ⟨by linarith [mul_le_mul_of_nonneg_left hy.1 hr.le], by linarith [mul_le_mul_of_nonneg_left hy.2 hr.le]⟩
  simp only [eval_sub, eval_C, eval_comp, eval_add, eval_mul, eval_X]
  exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Markov's inequality as a bound on differences. -/
theorem markov_inequality_sub {l u y : ℝ} (hp : p.natDegree ≤ n) (h : ∀ y ∈ Icc a b, p.eval y ∈ Icc l u) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : |p.eval y - p.eval x| * (b - a) ≤ n ^ 2 * (u - l) * |y - x| := by
  obtain ⟨c, hc, e⟩ := exists_sub_eq_mul_of_hasDerivAt (a := x) (b := y) fun z _ => p.hasDerivAt z
  rw [e, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (markov_inequality_Icc hp h (ordConnected_Icc.uIcc_subset hx hy hc)) (abs_nonneg _)

/-! ## Polynomials that are bounded at the integers -/

private theorem exists_slope_bound {N : ℕ} {l u : ℝ} (hp : p.natDegree ≤ n) (h : ∀ i ≤ N, p.eval (i : ℝ) ∈ Icc l u) :
    ∃ c, c * N ≤ n ^ 2 * (c + u - l) ∧
      ∀ x ∈ Icc (0 : ℝ) N, |(derivative p).eval x| ≤ c ∧ p.eval x ∈ Icc (l - c / 2) (u + c / 2) := by
  obtain ⟨z, hz, max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := N)).exists_isMaxOn ⟨0, le_rfl, N.cast_nonneg⟩
    (HasDerivAt.continuousOn fun y _ => (derivative p).hasDerivAt y).abs
  have range (x : ℝ) (hx : x ∈ Icc (0 : ℝ) N) :
      p.eval x ∈ Icc (l - |(derivative p).eval z| / 2) (u + |(derivative p).eval z| / 2) := by
    have h₁ := Nat.floor_le (show 0 ≤ x + 1 / 2 by linarith [hx.1])
    have h₂ := Nat.lt_floor_add_one (x + 1 / 2)
    generalize ⌊x + 1 / 2⌋₊ = i at h₁ h₂
    have hi : i ≤ N := Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).1 (by push_cast; linarith [hx.2]))
    have := abs_le.1 ((abs_sub_le_mul_of_hasDerivAt (s := Icc 0 N) (x := i) (fun y _ => p.hasDerivAt y) (isMaxOn_iff.1 max)
      ⟨i.cast_nonneg, Nat.cast_le.2 hi⟩ hx).trans
      (mul_le_mul_of_nonneg_left (show |x - i| ≤ 1 / 2 from abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)))
    exact ⟨by linarith [(h i hi).1, this.1], by linarith [(h i hi).2, this.2]⟩
  exact ⟨_, by linarith [markov_inequality_Icc hp range hz], fun x hx => ⟨max hx, range x hx⟩⟩

/-- The theorem of Ehlich and Zeller and of Rivlin and Cheney: if a polynomial of degree `n` maps `0, …, N` into `[l, u]`
and has slope at least `c` somewhere on `[0, N]`, then `n ^ 2 ≥ c N / (c + u - l)`. -/
theorem ehlich_zeller {N : ℕ} {c l u : ℝ} (hp : p.natDegree ≤ n) (h : ∀ i ≤ N, p.eval (i : ℝ) ∈ Icc l u)
    (hx : x ∈ Icc (0 : ℝ) N) (hc : 0 ≤ c) (steep : c ≤ |(derivative p).eval x|) : c * N ≤ n ^ 2 * (c + u - l) := by
  obtain ⟨d, hd, bound⟩ := exists_slope_bound hp h
  rcases le_total (N : ℝ) (n ^ 2) with hn | hn
  · linarith [mul_le_mul_of_nonneg_left hn hc,
      mul_le_mul_of_nonneg_left ((h 0 N.zero_le).1.trans (h 0 N.zero_le).2) (sq_nonneg (n : ℝ))]
  · linarith [mul_le_mul_of_nonneg_left (steep.trans (bound x hx).1) (sub_nonneg.2 hn)]

/-- The same for a polynomial that jumps by `c` between two consecutive integers. -/
theorem ehlich_zeller_of_jump {N k : ℕ} {c l u : ℝ} (hp : p.natDegree ≤ n) (h : ∀ i ≤ N, p.eval (i : ℝ) ∈ Icc l u) (hk : k < N)
    (hc : 0 ≤ c) (jump : c ≤ |p.eval ((k : ℝ) + 1) - p.eval (k : ℝ)|) : c * N ≤ n ^ 2 * (c + u - l) := by
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_one (k : ℝ))
    (HasDerivAt.continuousOn fun y _ => p.hasDerivAt y) fun y _ => p.hasDerivAt y
  rw [add_sub_cancel_left, div_one] at e
  exact ehlich_zeller hp h ⟨k.cast_nonneg.trans hx.1.le, hx.2.le.trans (by exact_mod_cast hk)⟩ hc (e ▸ jump)

/-- A polynomial of degree below `√N` that is bounded at `0, …, N` is bounded on all of `[0, N]`. -/
theorem abs_eval_le_of_bounded_on_integers {N : ℕ} (hp : p.natDegree ≤ n) (h : ∀ i ≤ N, |p.eval (i : ℝ)| ≤ M) (hn : n ^ 2 < N)
    (hx : x ∈ Icc (0 : ℝ) N) : |p.eval x| ≤ M * N / (N - n ^ 2) := by
  obtain ⟨c, hc, bound⟩ := exists_slope_bound hp fun i hi => abs_le.1 (h i hi)
  have pos : (0 : ℝ) < N - n ^ 2 := sub_pos.2 (by exact_mod_cast hn)
  have : |p.eval x| ≤ M + c / 2 := abs_le.2 ⟨by linarith [(bound x hx).2.1], (bound x hx).2.2⟩
  rw [le_div_iff₀ pos]
  linarith [mul_le_mul_of_nonneg_right this pos.le]

end Polynomial
