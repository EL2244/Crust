import DelsarteLimit.Sheet.Quarter
import DelsarteLimit.Sheet.SquareRoot

/-! # The radical `M(q) = √(4 q² + k² (1 - q²)²)`

This is the paper's `m = √(p² + k²)`, where `p = 2 q / (1 - q²)`, with its denominator cleared (Section 8.1). It is real
on the slit, vanishes at the slit's tip `i σ`, and is a real multiple of `q` on the cut and on the circle. -/

noncomputable section

open Set Metric Real

namespace DelsarteLimit

variable {k σ s : ℝ} {q : ℂ}

/-! ## The length of the slit and the modulus -/

/-- The modulus `k` that belongs to a slit of length `σ`. -/
def modulus (σ : ℝ) : ℝ := 2 * σ / (1 + σ ^ 2)

theorem modulus_mem (hσ : σ ∈ Ioc 0 1) : modulus σ ∈ Ioc 0 1 := by
  have := hσ.1
  exact ⟨by unfold modulus; positivity, (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (1 - σ)])⟩

/-- Every modulus belongs to a slit, namely the one of length `k / (1 + k')`. -/
theorem exists_modulus_eq (hk : k ∈ Ioc 0 1) : ∃ σ ∈ Ioc 0 1, modulus σ = k := by
  have square : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (by nlinarith [hk.1, hk.2])
  have nonneg := sqrt_nonneg (1 - k ^ 2)
  generalize √(1 - k ^ 2) = c at square nonneg
  have := hk.1
  have : 0 < 1 + c := by linarith
  refine ⟨k / (1 + c), ⟨by positivity, (div_le_one this).2 (by linarith [hk.2])⟩, ?_⟩
  rw [modulus, div_eq_iff (by positivity)]
  field_simp
  linarith

theorem le_modulus_mul (hσ : σ ∈ Ioc 0 1) (hs : s ≤ σ) : 2 * s ≤ modulus σ * (1 + s ^ 2) := by
  rw [modulus, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : 0 ≤ 1 - s * σ := by nlinarith [hσ.1, hσ.2]
  nlinarith [mul_nonneg (sub_nonneg.2 hs) this]

theorem modulus_mul_le (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Icc σ 1) : modulus σ * (1 + s ^ 2) ≤ 2 * s := by
  rw [modulus, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : 0 ≤ 1 - s * σ := by nlinarith [hσ.1, hσ.2, hs.2]
  nlinarith [mul_nonneg (sub_nonneg.2 hs.1) this]

/-! ## The radical on the quarter disc -/

/-- The square of the radical. -/
def radicand (k : ℝ) (q : ℂ) : ℂ := 4 * q ^ 2 + k ^ 2 * (1 - q ^ 2) ^ 2

/-- The radical `M`. -/
def radical (k : ℝ) (q : ℂ) : ℂ := Complex.sqrt (radicand k q)

theorem radical_sq (k : ℝ) (q : ℂ) : radical k q ^ 2 = 4 * q ^ 2 + k ^ 2 * (1 - q ^ 2) ^ 2 := Complex.sq_sqrt _

theorem radicand_im (k : ℝ) (q : ℂ) :
    (radicand k q).im = 4 * q.re * q.im * (2 * (1 - k ^ 2) + k ^ 2 * (q.re ^ 2 + (1 - q.im ^ 2))) := by
  simp [radicand, sq]
  ring

/-- The radicand maps the quarter disc into the closed upper half-plane, where the square root is continuous. -/
theorem radicand_im_nonneg (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 0 ≤ (radicand k q).im := by
  obtain ⟨hx, hy, norm⟩ := hq
  have : 0 ≤ 1 - k ^ 2 := by nlinarith [hk.1, hk.2]
  have : 0 ≤ 1 - q.im ^ 2 := by nlinarith [Complex.im_le_norm q]
  rw [radicand_im]
  positivity

theorem radical_re_nonneg (k : ℝ) (q : ℂ) : 0 ≤ (radical k q).re := Complex.re_sqrt_nonneg _

theorem radical_im_nonneg (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 0 ≤ (radical k q).im :=
  Complex.im_sqrt_nonneg (radicand_im_nonneg hk hq)

theorem continuousOn_radical (hk : k ∈ Ioc 0 1) : ContinuousOn (radical k) quarter :=
  Complex.continuousOn_sqrt_im_nonneg.comp (f := radicand k) (Continuous.continuousOn (by unfold radicand; fun_prop))
    fun _ hq => radicand_im_nonneg hk hq

theorem radical_ofReal (k x : ℝ) : radical k x = (√(4 * x ^ 2 + k ^ 2 * (1 - x ^ 2) ^ 2) : ℝ) := by
  rw [← Complex.sqrt_ofReal (by positivity), radical, radicand]
  push_cast
  rfl

theorem radical_zero (hk : k ∈ Ioc 0 1) : radical k 0 = k :=
  Complex.sqrt_eq_of_sq_eq (by simp [radicand]) hk.1.le le_rfl

theorem radical_one (k : ℝ) : radical k 1 = 2 := Complex.sqrt_eq_of_sq_eq (by norm_num [radicand]) (by simp) (by simp)

/-- On the slit the radical is real. -/
theorem radical_slit (hs : 0 ≤ s) (h : 2 * s ≤ k * (1 + s ^ 2)) :
    radical k (s * Complex.I) = (√((k * (1 + s ^ 2)) ^ 2 - (2 * s) ^ 2) : ℝ) := by
  rw [← Complex.sqrt_ofReal (sub_nonneg.2 (pow_le_pow_left₀ (by positivity) h 2)), radical, radicand, mul_pow,
    Complex.I_sq]
  congr 1
  push_cast
  ring

/-- On the cut the radical is imaginary. -/
theorem radical_cut (hk : 0 ≤ k) (h : k * (1 + s ^ 2) ≤ 2 * s) :
    radical k (s * Complex.I) = (√((2 * s) ^ 2 - (k * (1 + s ^ 2)) ^ 2) : ℝ) * Complex.I := by
  refine Complex.sqrt_eq_of_sq_eq ?_ (by simp) (by simp)
  rw [mul_pow, ← Complex.ofReal_pow, sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (by positivity) h 2)), radicand,
    mul_pow (s : ℂ), Complex.I_sq]
  push_cast
  ring

/-- At `q = e^(iθ)` the radical is `2 q Δ(θ)`. -/
theorem radical_circle (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (norm : ‖q‖ = 1) :
    radical k q = 2 * q * (√(1 - k ^ 2 * q.im ^ 2) : ℝ) := by
  obtain ⟨hx, hy, -⟩ := hq
  have circle : q.re ^ 2 + q.im ^ 2 = 1 := by rw [← Complex.sq_norm_sub_sq_re, norm]; ring
  have : 1 - q ^ 2 = -(2 * q * q.im * Complex.I) := by
    apply Complex.ext <;> simp [sq] <;> linarith
  refine Complex.sqrt_eq_of_sq_eq ?_ (by simp; positivity) (by simp; positivity)
  rw [mul_pow, ← Complex.ofReal_pow, sq_sqrt, radicand, this]
  · push_cast
    linear_combination (-4 * (k : ℂ) ^ 2 * q ^ 2 * (q.im : ℂ) ^ 2) * Complex.I_sq
  · have : k ^ 2 ≤ 1 := by nlinarith [hk.1, hk.2]
    nlinarith [sq_nonneg q.re, sq_nonneg q.im]

/-- `M + 2 q` has a logarithm on the quarter disc, since `M` and `q` lie in the first quadrant and are not both zero. -/
theorem radical_add_mem_slitPlane (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : radical k q + 2 * q ∈ Complex.slitPlane := by
  by_contra h
  have := radical_re_nonneg k q
  have := radical_im_nonneg hk hq
  obtain ⟨re, im⟩ : (radical k q).re + 2 * q.re ≤ 0 ∧ (radical k q).im + 2 * q.im = 0 := by
    simpa [Complex.mem_slitPlane_iff] using h
  obtain rfl : q = 0 := Complex.ext (by simp; linarith [hq.1]) (by simp; linarith [hq.2.1])
  simp [radical_zero hk] at re
  linarith [hk.1]

/-! ## Where the radical is holomorphic -/

/-- An open set, star-shaped about `0`, that contains the half disc and its two corners. -/
def domain (k : ℝ) : Set ℂ := {q | 0 < q.re ∧ |q.im| < 1} ∪ ball 0 (k / 4)

theorem extendedHalfDisc_subset_domain (hk : k ∈ Ioc 0 1) : extendedHalfDisc (k / 4) ⊆ domain k := by
  rintro q ((hq | hq) | hq)
  · exact .inl ⟨hq.1, (Complex.abs_im_le_norm q).trans_lt hq.2⟩
  · exact .inr hq
  · rw [mem_ball, dist_eq_norm] at hq
    have re : |q.re - 1| ≤ ‖q - 1‖ := by simpa using Complex.abs_re_le_norm (q - 1)
    have im : |q.im| ≤ ‖q - 1‖ := by simpa using Complex.abs_im_le_norm (q - 1)
    exact .inl ⟨by linarith [(abs_le.1 re).1, hk.2], by linarith [hk.2]⟩

theorem ofReal_mem_domain (hk : k ∈ Ioc 0 1) (hs : 0 ≤ s) : (s : ℂ) ∈ domain k := by
  rcases hs.eq_or_lt with rfl | pos
  · exact .inr (by simpa using hk.1)
  · exact .inl ⟨pos, by simp⟩

/-- Near `0` the radicand stays close to `k²`. -/
private theorem le_radicand_re (hk : k ∈ Ioc 0 1) (hq : ‖q‖ < k / 4) : (3 * k / 4) ^ 2 ≤ (radicand k q).re := by
  have small : ‖q ^ 2‖ ≤ k ^ 2 / 16 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have k₁ : k ^ 2 ≤ 1 := by nlinarith [hk.1, hk.2]
  rw [radicand]
  generalize q ^ 2 = u at small
  have re := abs_le.1 ((Complex.abs_re_le_norm u).trans small)
  have im := abs_le.1 ((Complex.abs_im_le_norm u).trans small)
  have : 13 / 16 ≤ (1 - u.re) ^ 2 - u.im ^ 2 := by nlinarith [sq_nonneg u.re, re.2, im.1, im.2]
  have e : (4 * u + k ^ 2 * (1 - u) ^ 2).re = 4 * u.re + k ^ 2 * ((1 - u.re) ^ 2 - u.im ^ 2) := by simp [sq]
  rw [e]
  nlinarith [re.1, mul_le_mul_of_nonneg_left this (sq_nonneg k)]

/-- On the domain the radicand avoids the negative axis. -/
theorem radicand_mem_slitPlane (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) : radicand k q ∈ Complex.slitPlane := by
  have := hk.1
  rcases hq with ⟨hx, hy⟩ | hq
  · by_cases real : q.im = 0
    · have : (radicand k q).re = 4 * q.re ^ 2 + k ^ 2 * (1 - q.re ^ 2) ^ 2 := by simp [radicand, sq, real]
      exact .inl (by rw [this]; positivity)
    · have : 0 ≤ 1 - k ^ 2 := by nlinarith [hk.2]
      have : 0 < 1 - q.im ^ 2 := by nlinarith [abs_lt.1 hy]
      exact .inr (by rw [radicand_im]; positivity)
  · exact .inl (lt_of_lt_of_le (by positivity) (le_radicand_re hk (by simpa using hq)))

theorem radical_re_pos (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) : 0 < (radical k q).re :=
  Complex.re_sqrt_pos (radicand_mem_slitPlane hk hq)

theorem radical_add_re_pos (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) : 0 < (radical k q + 2 * q).re := by
  have e : (radical k q + 2 * q).re = (radical k q).re + 2 * q.re := by simp
  have pos := radical_re_pos hk hq
  rcases hq with ⟨hx, -⟩ | hq
  · linarith
  · rw [mem_ball, dist_zero_right] at hq
    have : 3 * k / 4 ≤ (radical k q).re :=
      le_of_pow_le_pow_left₀ two_ne_zero pos.le ((le_radicand_re hk hq).trans (Complex.re_le_re_sqrt_sq _))
    linarith [(abs_le.1 (Complex.abs_re_le_norm q)).1, hk.1]

theorem hasDerivAt_radical (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) :
    HasDerivAt (radical k) ((4 * q - 2 * k ^ 2 * q * (1 - q ^ 2)) / radical k q) q := by
  have inside : HasDerivAt (radicand k) (2 * (4 * q - 2 * k ^ 2 * q * (1 - q ^ 2))) q := by
    unfold radicand
    differentiate
    ring
  refine ((Complex.hasDerivAt_sqrt' (radicand_mem_slitPlane hk hq)).comp q inside).congr_deriv ?_
  have := Complex.ne_zero_of_re_pos (radical_re_pos hk hq)
  rw [← radical]
  field_simp

/-! ## A quarter turn

The function `log (M + 2 q)` is real on the real axis, and has imaginary part `π / 2` on the cut. -/

theorem regular_log_radical_add (hk : k ∈ Ioc 0 1) : Regular (k / 4) fun q => Complex.log (radical k q + 2 * q) where
  continuousOn := ((continuousOn_radical hk).fun_add (by fun_prop)).clog fun _ => radical_add_mem_slitPlane hk
  differentiableOn q hq :=
    have hq := extendedHalfDisc_subset_domain hk hq
    ((hasDerivAt_radical hk hq).differentiableAt.differentiableWithinAt.fun_add (by fun_prop)).clog
      (.inl (radical_add_re_pos hk hq))
  im_eq_zero x hx := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    exact ⟨(radical_add_re_pos hk (extendedHalfDisc_subset_domain hk hx)).le, by simp [radical_ofReal]⟩

/-- On the cut, `M + 2 q` is a positive multiple of `i`. -/
theorem log_radical_add_on_cut (hσ : σ ∈ Ioc 0 1) (hq : q ∈ cut σ) :
    (Complex.log (radical (modulus σ) q + 2 * q)).im = π / 2 := by
  have pos := hσ.1.trans_le hq.2.1
  rw [eq_mul_I hq.1, radical_cut (modulus_mem hσ).1.le (modulus_mul_le hσ hq.2), ← mul_assoc, ← add_mul,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.log_im,
    Complex.arg_real_mul _ (by positivity), Complex.arg_I]

end DelsarteLimit
