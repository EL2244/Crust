import Mathlib

/-! # An explicit function in place of Runge's theorem (Lemma 11.2)

On the right half of the unit disc we want an odd function `h` with a critical point at `1`, whose real part is smaller
than `h 1` on the rest of the circle, but for a given arc. The paper gets one from the theorems of Runge and of Hartogs
and Rosenthal. We take the identity and add a Poisson kernel whose poles lie just outside that arc. The kernel is
`w / (w² + s²)`, where `w` is nearly `(1/v - v) / 2`, which maps the circle into the imaginary axis. -/

noncomputable section

open Set Filter Topology

namespace DelsarteLimit

/-- The function `h`, for the arc of the circle on which the real part lies between `x₁` and `x₂`. -/
structure Bump (x₁ x₂ : ℝ) (h : ℂ → ℂ) : Prop where
  analyticAt : ∀ v : ℂ, 0 ≤ v.re → ‖v‖ ≤ 1 → AnalyticAt ℂ h v
  real : ∀ v : ℂ, v.im = 0 → (h v).im = 0
  imaginary : ∀ v : ℂ, v.re = 0 → (h v).re = 0
  le_re : ∀ v : ℂ, 0 ≤ v.re → ‖v‖ ≤ 1 → v.re ≤ (h v).re
  re_lt : ∀ v : ℂ, v.re ∈ Ico 0 1 → ‖v‖ = 1 → v.re ∉ Ioo x₁ x₂ → (h v).re < 1
  /-- Near `1`, the function is `1 + b (v - 1)²` to second order. -/
  critical : ∃ b > (0 : ℝ), ∃ g : ℂ → ℂ, Tendsto g (𝓝 1) (𝓝 b) ∧ ∀ v, h v = 1 + g v * (v - 1) ^ 2

namespace Bump

variable {ε s : ℝ} {v : ℂ}

/-- The function `w`. The perturbation by `ε` moves the image of the circle slightly into the right half-plane. -/
def flatten (ε : ℝ) (v : ℂ) : ℂ := (1 - v ^ 2) * (1 + ε * v ^ 2) / (2 * v)

/-- `w² + s²`, multiplied by `(2 v)²` to make it a polynomial. -/
def denominator (ε s : ℝ) (v : ℂ) : ℂ := ((1 - v ^ 2) * (1 + ε * v ^ 2)) ^ 2 + (2 * s * v) ^ 2

/-- `w / (w² + s²)` for `w = flatten ε v`, in a form that is holomorphic at `0`. -/
def kernel (ε s : ℝ) (v : ℂ) : ℂ := 2 * v * ((1 - v ^ 2) * (1 + ε * v ^ 2)) / denominator ε s v

theorem denominator_eq (hv : v ≠ 0) : denominator ε s v = (2 * v) ^ 2 * (flatten ε v ^ 2 + s ^ 2) := by
  rw [denominator, flatten]; field_simp

theorem kernel_eq (hv : v ≠ 0) : kernel ε s v = flatten ε v / (flatten ε v ^ 2 + s ^ 2) := by
  rw [kernel, denominator_eq hv, ← div_div]; congr 1; rw [flatten]; field_simp

/-- The real and imaginary parts of `w`. -/
theorem flatten_eq (hv : v ≠ 0) :
    (flatten ε v).re = v.re / 2 * ((Complex.normSq v)⁻¹ - 1 + ε * (1 - v.re ^ 2 + 3 * v.im ^ 2)) ∧
    (flatten ε v).im = -v.im / 2 * ((Complex.normSq v)⁻¹ + 1 + ε * (3 * v.re ^ 2 - v.im ^ 2 - 1)) := by
  rw [show flatten ε v = (1 / 2 : ℝ) * (v⁻¹ - v + ε * (v - v * v * v)) by rw [flatten]; push_cast; field_simp]
  generalize h : (1 / 2 : ℝ) = c
  constructor <;> simp [Complex.inv_re, Complex.inv_im] <;> subst h <;> ring

theorem sq_add_sq_eq (w : ℂ) (s : ℝ) : w ^ 2 + s ^ 2 = (w - s * Complex.I) * (w - (-s : ℝ) * Complex.I) := by
  push_cast; linear_combination (s : ℂ) ^ 2 * Complex.I_sq

/-- The half disc is mapped into the right half-plane, and misses the poles. -/
theorem flatten_mem (hε : 0 < ε) (hv : v ≠ 0) (re : 0 ≤ v.re) (norm : ‖v‖ ≤ 1) :
    0 ≤ (flatten ε v).re ∧ ∀ s : ℝ, |s| ∈ Ioo 0 (1 - ε) → flatten ε v - s * Complex.I ≠ 0 := by
  obtain ⟨real, imag⟩ := flatten_eq (ε := ε) hv
  have parts : Complex.normSq v = v.re ^ 2 + v.im ^ 2 := by rw [Complex.normSq_apply, sq, sq]
  have pos := Complex.normSq_pos.2 hv
  have le : Complex.normSq v ≤ 1 := Complex.sq_norm v ▸ pow_le_one₀ (norm_nonneg _) norm
  have inv := (one_le_inv₀ pos).2 le
  have cancel := mul_inv_cancel₀ pos.ne'
  generalize (Complex.normSq v)⁻¹ = n at *
  have nonneg : 0 ≤ ε * (1 - v.re ^ 2 + 3 * v.im ^ 2) := mul_nonneg hε.le (by linarith [sq_nonneg v.im])
  refine ⟨real ▸ mul_nonneg (by positivity) (by linarith), fun s hs h => ?_⟩
  rw [sub_eq_zero.1 h] at real imag
  rw [show (s * Complex.I).re = 0 by simp] at real
  rw [show (s * Complex.I).im = s by simp] at imag
  -- The poles are imaginary, and `w` is imaginary in only two cases.
  rcases mul_eq_zero.1 real.symm with zero | zero
  · -- If `v` is imaginary, then `|w| ≥ 1 - ε`.
    rw [show v.re = 0 by linarith, ← sq_abs v.im] at imag parts
    have y₀ := abs_nonneg v.im
    have bound : |v.im| / 2 * (n + 1 + ε * (3 * 0 ^ 2 - |v.im| ^ 2 - 1)) ≤ |s| := by
      rw [imag, abs_mul, abs_div, abs_neg, abs_two]; gcongr; exact le_abs_self _
    generalize |v.im| = y at *
    have y₁ : y ≤ 1 := by nlinarith
    have : 2 ≤ y * n + y := by
      rw [parts] at cancel
      have : 0 < y := y₀.lt_of_ne (by rintro rfl; simp at cancel)
      exact le_of_mul_le_mul_left (by linarith [sq_nonneg (1 - y)]) this
    linarith [hs.2, mul_le_mul_of_nonneg_left y₁ hε.le, mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) y₀ y₁) hε.le]
  · -- If `v = 1`, then `w = 0`.
    have : 1 - v.re ^ 2 + 3 * v.im ^ 2 ≤ 0 := le_of_mul_le_mul_left (by linarith) hε
    have : v.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    simpa [imag, this] using hs.1

/-- By partial fractions, the real part is the mean of two Poisson kernels of the half-plane. -/
theorem re_kernel (hv : v ≠ 0) (ne : flatten ε v ^ 2 + s ^ 2 ≠ 0) : 2 * (kernel ε s v).re =
    (flatten ε v).re / Complex.normSq (flatten ε v - s * Complex.I) +
      (flatten ε v).re / Complex.normSq (flatten ε v - (-s : ℝ) * Complex.I) := by
  have : 2 * kernel ε s v = (flatten ε v - s * Complex.I)⁻¹ + (flatten ε v - (-s : ℝ) * Complex.I)⁻¹ := by
    rw [sq_add_sq_eq] at ne
    rw [kernel_eq hv, sq_add_sq_eq, inv_add_inv (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]
    push_cast; ring
  simpa [Complex.inv_re] using congrArg Complex.re this

/-- On the circle and away from the poles, the kernel's real part is `O(ε)` and vanishes to second order at `1`. -/
theorem re_kernel_le {d : ℝ} (hε : ε ∈ Ioc 0 d) (re : 0 ≤ v.re) (norm : ‖v‖ = 1) (ne : flatten ε v ^ 2 + s ^ 2 ≠ 0)
    (far : 2 * d ≤ |(|v.im| - |s|)|) : (kernel ε s v).re ≤ 4 * ε * (1 - v.re) / d ^ 2 := by
  have hv : v ≠ 0 := norm_pos_iff.1 (norm ▸ one_pos)
  obtain ⟨real, imag⟩ := flatten_eq (ε := ε) hv
  have circle : v.im ^ 2 = 1 - v.re ^ 2 := by rw [← Complex.sq_norm_sub_sq_re, norm, one_pow]
  rw [← Complex.sq_norm, norm, one_pow, inv_one, circle] at real imag
  obtain ⟨ε₀, εd⟩ := hε
  have hd := ε₀.trans_le εd
  have x₁ : 0 ≤ 1 - v.re := sub_nonneg.2 (norm ▸ Complex.re_le_norm v)
  -- The point `w` is close to `-i Im v`, and so is at distance at least `d` from both poles.
  have small : (flatten ε v).re ≤ 4 * ε * (1 - v.re) := by
    linarith [show 0 ≤ ε * (1 - v.re) ^ 2 * (2 + v.re) by positivity]
  have close : |(flatten ε v).im + v.im| ≤ ε * 1 * 1 := by
    rw [show (flatten ε v).im + v.im = ε * v.im * (1 - 2 * v.re ^ 2) by rw [imag]; ring,
      abs_mul, abs_mul, abs_of_pos ε₀]
    gcongr
    exacts [norm ▸ Complex.abs_im_le_norm v, abs_le.2 ⟨by linarith [sq_nonneg v.im], by linarith [sq_nonneg v.re]⟩]
  have each (t : ℝ) (ht : |t| = |s|) :
      (flatten ε v).re / Complex.normSq (flatten ε v - t * Complex.I) ≤ 4 * ε * (1 - v.re) / d ^ 2 := by
    have : d ≤ |(flatten ε v).im - t| := by
      have h₁ := abs_abs_sub_abs_le_abs_sub v.im (-t)
      have h₂ := abs_sub ((flatten ε v).im + v.im) ((flatten ε v).im - t)
      rw [abs_neg, ht] at h₁
      rw [show (flatten ε v).im + v.im - ((flatten ε v).im - t) = v.im - -t by ring] at h₂
      linarith
    refine div_le_div₀ (by positivity) small (by positivity) ((pow_le_pow_left₀ hd.le this 2).trans ?_)
    simpa [sq] using Complex.im_sq_le_normSq (flatten ε v - t * Complex.I)
  linarith [re_kernel hv ne, each s rfl, each (-s) (abs_neg s)]

theorem flatten_sq_add_sq_ne_zero (hε : 0 < ε) (hs : |s| ∈ Ioo 0 (1 - ε)) (hv : v ≠ 0) (re : 0 ≤ v.re)
    (norm : ‖v‖ ≤ 1) : flatten ε v ^ 2 + s ^ 2 ≠ 0 :=
  have miss := (flatten_mem hε hv re norm).2
  sq_add_sq_eq _ s ▸ mul_ne_zero (miss s hs) (miss (-s) (by rwa [abs_neg]))

theorem denominator_ne_zero (hε : 0 < ε) (hs : |s| ∈ Ioo 0 (1 - ε)) (re : 0 ≤ v.re) (norm : ‖v‖ ≤ 1) :
    denominator ε s v ≠ 0 := by
  by_cases hv : v = 0
  · simp [hv, denominator]
  · rw [denominator_eq hv]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hv)) (flatten_sq_add_sq_ne_zero hε hs hv re norm)

theorem analyticAt_kernel (h : denominator ε s v ≠ 0) : AnalyticAt ℂ (kernel ε s) v :=
  .fun_div (by fun_prop) (by unfold denominator; fun_prop) h

theorem re_kernel_nonneg (hε : 0 < ε) (hs : |s| ∈ Ioo 0 (1 - ε)) (re : 0 ≤ v.re) (norm : ‖v‖ ≤ 1) :
    0 ≤ (kernel ε s v).re := by
  by_cases hv : v = 0
  · simp [hv, kernel]
  have nonneg (z) := div_nonneg (flatten_mem hε hv re norm).1 (Complex.normSq_nonneg z)
  refine le_of_mul_le_mul_left ?_ two_pos
  rw [mul_zero, re_kernel hv (flatten_sq_add_sq_ne_zero hε hs hv re norm)]
  exact add_nonneg (nonneg _) (nonneg _)

/-- The identity, plus the multiple of the kernel that cancels its derivative at `1`. -/
def bump (ε s : ℝ) (v : ℂ) : ℂ := v + (s ^ 2 / (1 + ε) : ℝ) * kernel ε s v

theorem re_bump : (bump ε s v).re = v.re + s ^ 2 / (1 + ε) * (kernel ε s v).re := by
  rw [bump, Complex.add_re, Complex.re_ofReal_mul]

/-- An expansion that holds near `1` can be made to hold everywhere. -/
theorem expansion_of_eventually {h g : ℂ → ℂ} {b : ℂ} (lim : Tendsto g (𝓝 1) (𝓝 b))
    (eq : ∀ᶠ v in 𝓝 1, h v = 1 + g v * (v - 1) ^ 2) :
    ∃ g : ℂ → ℂ, Tendsto g (𝓝 1) (𝓝 b) ∧ ∀ v, h v = 1 + g v * (v - 1) ^ 2 := by
  classical
  refine ⟨fun v => if v = 1 then g v else (h v - 1) / (v - 1) ^ 2, lim.congr' (eq.mono fun v eq => ?_), fun v => ?_⟩
  · by_cases one : v = 1
    · simp [one]
    · simp [one, eq, sub_ne_zero.2 one]
  · by_cases one : v = 1
    · simp [one, eq.self_of_nhds]
    · simp [one, sub_ne_zero.2 one]

/-- The bump has a critical point at `1`. -/
theorem bump_expansion (hε : 0 < ε) (hs : |s| ∈ Ioo 0 (1 - ε)) : ∃ g : ℂ → ℂ,
    Tendsto g (𝓝 1) (𝓝 ((1 - 3 * ε) / 2 / (1 + ε) : ℝ)) ∧ ∀ v, bump ε s v = 1 + g v * (v - 1) ^ 2 := by
  have pos : (1 + ε : ℂ) ≠ 0 := by exact_mod_cast (show 1 + ε ≠ 0 by positivity)
  have at_one := flatten_sq_add_sq_ne_zero (v := 1) hε hs one_ne_zero zero_le_one norm_one.le
  have smooth : ContinuousAt (flatten ε) 1 := by unfold flatten; fun_prop (disch := simp)
  have below : ContinuousAt (fun v => flatten ε v ^ 2 + s ^ 2) 1 := by fun_prop
  -- We write the quotient by `(v - 1)²` down. It is continuous at `1`.
  let g (v : ℂ) := ((1 - ε * v * (v + 2)) / (2 * v) +
    (v - 1) * ((1 + v) * (1 + ε * v ^ 2) / (2 * v)) ^ 3 / (flatten ε v ^ 2 + s ^ 2)) / (1 + ε)
  have continuous : ContinuousAt g 1 := by unfold g; fun_prop (disch := simp [at_one])
  have value : g 1 = ((1 - 3 * ε) / 2 / (1 + ε) : ℝ) := by simp only [g]; push_cast; ring
  refine expansion_of_eventually (g := g) (value ▸ continuous.tendsto) ?_
  filter_upwards [eventually_ne_nhds (one_ne_zero' ℂ), below.eventually_ne at_one] with v hv hw
  have w : flatten ε v = (1 - v) * ((1 + v) * (1 + ε * v ^ 2) / (2 * v)) := by rw [flatten]; ring
  have u : (1 + v) * (1 + ε * v ^ 2) / (2 * v) = 1 + ε - (v - 1) * ((1 - ε * v * (v + 2)) / (2 * v)) := by
    field_simp; ring
  simp only [g, bump, kernel_eq hv]
  push_cast
  generalize (1 + v) * (1 + ε * v ^ 2) / (2 * v) = a, (1 - ε * v * (v + 2)) / (2 * v) = b, flatten ε v = c at w u hw
  field_simp
  rw [w, u]; ring

/-- The imaginary parts on the arc fill some interval `(s - 2 d, s + 2 d)`. -/
theorem exists_poles {x₁ x₂ : ℝ} (h₁ : 0 ≤ x₁) (h : x₁ < x₂) (h₂ : x₂ ≤ 1) : ∃ s > 0, ∃ d > 0, s + 2 * d ≤ 1 ∧
    ∀ v : ℂ, 0 ≤ v.re → ‖v‖ = 1 → v.re ∉ Ioo x₁ x₂ → 2 * d ≤ |(|v.im| - |s|)| := by
  obtain ⟨s, d, hd, lower, upper⟩ : ∃ s d, 0 < d ∧ √(1 - x₂ ^ 2) = s - 2 * d ∧ √(1 - x₁ ^ 2) = s + 2 * d :=
    ⟨(√(1 - x₁ ^ 2) + √(1 - x₂ ^ 2)) / 2, (√(1 - x₁ ^ 2) - √(1 - x₂ ^ 2)) / 4,
      div_pos (sub_pos.2 (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith))) four_pos, by ring, by ring⟩
  have hs : 0 < s := by linarith [Real.sqrt_nonneg (1 - x₂ ^ 2)]
  refine ⟨s, hs, d, hd, upper ▸ Real.sqrt_le_one.2 (by linarith [sq_nonneg x₁]), fun v re norm off => ?_⟩
  have im : |v.im| = √(1 - v.re ^ 2) := by rw [← Real.sqrt_sq_eq_abs, ← Complex.sq_norm_sub_sq_re, norm, one_pow]
  rw [im, abs_of_pos hs, le_abs]
  rcases le_or_gt v.re x₁ with le | gt
  · exact .inl (by linarith [Real.sqrt_le_sqrt (show 1 - x₁ ^ 2 ≤ 1 - v.re ^ 2 by nlinarith)])
  · have := not_lt.1 fun lt => off ⟨gt, lt⟩
    exact .inr (by linarith [Real.sqrt_le_sqrt (show 1 - v.re ^ 2 ≤ 1 - x₂ ^ 2 by nlinarith)])

end Bump

open Bump in
/-- Every arc has a bump. -/
theorem exists_bump {x₁ x₂ : ℝ} (h₁ : 0 ≤ x₁) (h : x₁ < x₂) (h₂ : x₂ ≤ 1) : ∃ h, Bump x₁ x₂ h := by
  obtain ⟨s, hs, d, hd, s₁, far⟩ := exists_poles h₁ h h₂
  obtain ⟨ε, hε, eq⟩ : ∃ ε, 0 < ε ∧ d ^ 2 = 8 * ε := ⟨d ^ 2 / 8, by positivity, by ring⟩
  have εd : ε ≤ d / 8 := by nlinarith
  have mem : |s| ∈ Ioo 0 (1 - ε) := by rw [abs_of_pos hs]; exact ⟨hs, by linarith⟩
  have c₀ : 0 ≤ s ^ 2 / (1 + ε) := by positivity
  have c₁ : s ^ 2 / (1 + ε) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  exact ⟨bump ε s, {
    analyticAt v re norm :=
      analyticAt_id.add (analyticAt_const.mul (analyticAt_kernel (denominator_ne_zero hε mem re norm)))
    real v hv := by rw [bump, Complex.add_im, Complex.im_ofReal_mul]; simp [kernel, denominator, Complex.div_im, sq, hv]
    imaginary v hv := by rw [re_bump]; simp [kernel, denominator, Complex.div_re, sq, hv]
    le_re v re norm := by rw [re_bump]; exact le_add_of_nonneg_right (mul_nonneg c₀ (re_kernel_nonneg hε mem re norm))
    re_lt v re norm off := by
      -- Off the arc, the kernel makes up at most half of what the identity has lost.
      have ne := flatten_sq_add_sq_ne_zero hε mem (norm_pos_iff.1 (norm ▸ one_pos)) re.1 norm.le
      have bound := re_kernel_le (d := d) ⟨hε, by linarith⟩ re.1 norm ne (far v re.1 norm off)
      rw [eq, show 4 * ε * (1 - v.re) / (8 * ε) = (1 - v.re) / 2 by field_simp; ring] at bound
      rw [re_bump]
      linarith [mul_le_mul_of_nonneg_left bound c₀, mul_le_mul_of_nonneg_right c₁ (sub_pos.2 re.2).le, re.2]
    critical := ⟨_, div_pos (by linarith) (by positivity), bump_expansion hε mem⟩ }⟩

end DelsarteLimit
