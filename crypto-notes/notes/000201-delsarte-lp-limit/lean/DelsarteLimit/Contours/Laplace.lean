import DelsarteLimit.Contours.Jets

/-! # The saddle point method

We need only the sign and a rough size of the integral through a saddle. So no Gaussian integral is evaluated, and we
make do with a factor `1 / N` where the paper has `1 / √N`. Up to a distance of about `N^(-1/3)` from the saddle the
phase has hardly turned, and beyond that distance the integrand is negligible.

An *amplitude* is a factor `z` with `a ≤ Re z` and `|z| ≤ 1 / a`. -/

open Set Metric Real Filter Topology MeasureTheory

namespace DelsarteLimit

variable {a c M h r y : ℝ} {F : ℕ → ℂ → ℂ}

theorem eventually_div_sq_le (C : ℝ) (ha : 0 < a) : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ∧ C / N ^ 2 ≤ a / N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max 1 (C / a)))] with N hN
  rw [max_le_iff, div_le_iff₀ ha] at hN
  have : (0 : ℝ) < N := by linarith [hN.1]
  exact ⟨hN.1, by rw [div_le_div_iff₀ (by positivity) this]; nlinarith [hN.2]⟩

/-- An amplitude keeps a positive real part when it is turned by a small angle. -/
theorem le_re_mul_exp {z w : ℂ} (ha : 0 < a) (re : a ≤ z.re) (norm : ‖z‖ ≤ a⁻¹) (phase : |w.im| ≤ a ^ 2 / 2) :
    exp w.re * (a / 2) ≤ (z * Complex.exp w).re := by
  have : ‖z * (Complex.exp (w.im * Complex.I) - 1)‖ ≤ a / 2 := by
    rw [norm_mul, mul_comm _ Complex.I]
    refine (mul_le_mul norm (norm_exp_I_mul_ofReal_sub_one_le.trans phase) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [show z * Complex.exp w = (exp w.re : ℝ) * (z + z * (Complex.exp (w.im * Complex.I) - 1)) by
    conv_lhs => rw [← Complex.re_add_im w, Complex.exp_add]
    push_cast; ring, Complex.re_ofReal_mul, Complex.add_re]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 ((Complex.abs_re_le_norm _).trans this)).1]) (exp_pos _).le

/-- The value `w` of a bell-shaped integrand at the distance `t` from its top. It is an amplitude `z` times `e^(N E)`.
The real part of `E` falls at least quadratically, but the phase turns only to third order. -/
def BellValue (a c M : ℝ) (N : ℕ) (t : ℝ) (w : ℂ) : Prop :=
  ∃ z E : ℂ, w = z * Complex.exp (N * E) ∧ a ≤ z.re ∧ ‖z‖ ≤ a⁻¹ ∧
    -(M * t) ≤ E.re ∧ E.re ≤ -(c * t ^ 2) ∧ |E.im| ≤ M * t ^ 3

/-- Near its top, the bell has positive real part. -/
theorem BellValue.le_re {N : ℕ} {t : ℝ} {w : ℂ} (bell : BellValue a c M N t w) (ha : 0 < a)
    (near : M * (N * t ^ 3) ≤ a ^ 2 / 2) : exp (-(M * (N * t))) * (a / 2) ≤ w.re := by
  obtain ⟨z, E, rfl, re, norm, low, -, phase⟩ := bell
  have N₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)) (le_re_mul_exp ha re norm ?_)
  · rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    linarith [mul_le_mul_of_nonneg_left low N₀]
  · rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg N₀]
    linarith [mul_le_mul_of_nonneg_left phase N₀]

/-- Further out, the bell is `O(1 / N²)`. -/
theorem BellValue.norm_le {N : ℕ} {t δ : ℝ} {w : ℂ} (bell : BellValue a c M N t w) (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) (N₀ : (0 : ℝ) < N) (far : δ ≤ N * t ^ 3) : ‖w‖ ≤ a⁻¹ * 720 / (c ^ 6 * δ ^ 4) / N ^ 2 := by
  obtain ⟨z, E, rfl, -, norm, -, high, -⟩ := bell
  have decay : c ^ 6 * N ^ 2 * δ ^ 4 / 720 ≤ exp (N * (c * t ^ 2)) :=
    calc _ ≤ c ^ 6 * N ^ 2 * (N * t ^ 3) ^ 4 / 720 := by gcongr
      _ = (N * (c * t ^ 2)) ^ 6 / Nat.factorial 6 := by norm_num [Nat.factorial]; ring
      _ ≤ _ := pow_div_factorial_le_exp _ (by positivity) 6
  calc _ ≤ a⁻¹ * (exp (N * (c * t ^ 2)))⁻¹ := by
        rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, ← exp_neg, ← mul_neg]
        gcongr
    _ ≤ a⁻¹ * (c ^ 6 * N ^ 2 * δ ^ 4 / 720)⁻¹ := by gcongr
    _ = _ := by field_simp

/-- A function that is at least `m` up to `u`, and is never below `-ε`, has integral at least `u m - ε`. -/
theorem le_integral_of_top_of_tail {g : ℝ → ℝ} {u m ε : ℝ} (cont : ContinuousOn g (uIcc 0 1)) (hu : u ∈ Icc 0 1)
    (hε : 0 ≤ ε) (top : ∀ t ∈ Icc 0 u, m ≤ g t) (tail : ∀ t ∈ Icc u 1, -ε ≤ g t) : u * m - ε ≤ ∫ t in 0..1, g t := by
  have first := (cont.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))).intervalIntegrable (μ := volume)
  have rest := (cont.mono (uIcc_subset_uIcc_right (Icc_subset_uIcc hu))).intervalIntegrable (μ := volume)
  have h₁ := intervalIntegral.integral_mono_on hu.1 intervalIntegrable_const first top
  have h₂ := intervalIntegral.integral_mono_on hu.2 intervalIntegrable_const rest tail
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals first rest]
  linarith [mul_nonneg hu.1 hε]

/-- A bell has a positive integral. Its top, of width `δ / N`, already outweighs anything negative in its tail. -/
theorem le_re_integral_bell (ha : 0 < a) (hc : 0 < c) (hM : 0 < M) :
    ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ g : ℝ → ℂ, ContinuousOn g (uIcc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, BellValue a c M N t (g t)) → b / N ≤ (∫ t in 0..1, g t).re := by
  obtain ⟨δ, hδ, small⟩ := exists_between (show 0 < min 1 (a ^ 2 / 2 / M) by positivity)
  rw [lt_min_iff, lt_div_iff₀' hM] at small
  obtain ⟨m, hm, em⟩ : ∃ m > 0, m = exp (-(M * δ)) * (a / 2) := ⟨_, by positivity, rfl⟩
  obtain ⟨C, hC, eC⟩ : ∃ C > 0, C = a⁻¹ * 720 / (c ^ 6 * δ ^ 4) := ⟨_, by positivity, rfl⟩
  refine ⟨δ * m / 2, by positivity, ?_⟩
  filter_upwards [eventually_div_sq_le C (show 0 < δ * m / 2 by positivity)] with N ⟨N₁, large⟩ g cont bell
  have N₀ : (0 : ℝ) < N := by linarith
  have tiny : 0 ≤ C / (N : ℝ) ^ 2 := by positivity
  have width : δ / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one N₀).2 (by linarith [small.1])⟩
  have positive {t} (ht : t ∈ Icc (0 : ℝ) 1) (near : N * t ^ 3 ≤ δ) :=
    (bell t ht).le_re ha ((mul_le_mul_of_nonneg_left near hM.le).trans small.2.le)
  have top (t) (ht : t ∈ Icc 0 (δ / N)) : m ≤ (g t).re := by
    have near : N * t ≤ δ := (le_div_iff₀' N₀).1 ht.2
    refine le_trans (by rw [em]; gcongr) (positive ⟨ht.1, ht.2.trans width.2⟩ (le_trans ?_ near))
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.1 (ht.2.trans width.2) (by omega)) N₀.le
  have tail (t) (ht : t ∈ Icc (δ / N) 1) : -(C / N ^ 2) ≤ (g t).re := by
    replace ht := Icc_subset_Icc_left width.1 ht
    rcases le_total (N * t ^ 3) δ with near | far
    · exact (neg_nonpos.2 tiny).trans (le_trans (by positivity) (positive ht near))
    · exact eC ▸ (abs_le.1 ((Complex.abs_re_le_norm _).trans ((bell t ht).norm_le ha hc hδ N₀ far))).1
  have real : ∫ t in 0..1, (g t).re = (∫ t in 0..1, g t).re :=
    intervalIntegral.intervalIntegral_re cont.intervalIntegrable
  linarith [le_integral_of_top_of_tail (g := fun t => (g t).re) (by fun_prop) width tiny top tail,
    show δ / N * m = 2 * (δ * m / 2 / N) by ring]

/-- Taylor's formula along the real axis. -/
theorem Jet.taylor_real (jet : Jet F y r M) (k n : ℕ) (hn : k + n ≤ 4) {t u : ℝ} (ht : |t| ≤ u) (ur : u ≤ r) :
    |(F k (y + t : ℝ)).re - ∑ i ∈ Finset.range n, (F (k + i) y).re / i.factorial * t ^ i| ≤ M * u ^ n := by
  have M₀ : 0 ≤ M :=
    (norm_nonneg _).trans (jet.norm_le 0 (by omega) y (mem_closedBall_self ((abs_nonneg t).trans (ht.trans ur))))
  have := jet.taylor_re (v := t) k n hn (by rw [Complex.norm_real]; exact ht.trans ur)
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at this
  exact this.trans (by gcongr)

/-- A convex function with a small derivative has a critical point nearby, where it is not much lower. -/
theorem Jet.exists_critical (jet : Jet F y r M) (hc : 0 < c) (convex : c ≤ (F 2 y).re) {u : ℝ}
    (hu : ‖F 1 y‖ = c * u / 2) (ur : u ≤ r) (small : M * u ≤ c / 2) :
    ∃ y' : ℝ, |y' - y| ≤ u ∧ (F 1 y').re = 0 ∧ c / 2 ≤ (F 2 y').re ∧ (F 0 y).re - c * u ^ 2 ≤ (F 0 y').re := by
  have u₀ : 0 ≤ u := by nlinarith [norm_nonneg (F 1 y)]
  have flat := (Complex.abs_re_le_norm (F 1 y)).trans_eq hu
  -- The derivative changes sign between `y - u` and `y + u`.
  have linear {t : ℝ} (ht : |t| ≤ u) : |(F 1 (y + t : ℝ)).re - ((F 1 y).re + (F 2 y).re * t)| ≤ M * u ^ 2 := by
    simpa [Finset.sum_range_succ] using jet.taylor_real 1 2 (by omega) ht ur
  have signs : 0 ∈ Icc (F 1 (y + -u : ℝ)).re (F 1 (y + u : ℝ)).re := by
    have left := (abs_le.1 (linear (t := -u) (by rw [abs_neg, abs_of_nonneg u₀]))).2
    have right := (abs_le.1 (linear (abs_of_nonneg u₀).le)).1
    obtain ⟨_, _⟩ := abs_le.1 flat
    constructor <;> linarith [mul_le_mul_of_nonneg_right small u₀, mul_le_mul_of_nonneg_right convex u₀]
  have near {s} (hs : s ∈ Icc (y + -u) (y + u)) : |s - y| ≤ u := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have cont : ContinuousOn (fun s : ℝ => (F 1 s).re) (Icc (y + -u) (y + u)) := HasDerivAt.continuousOn fun s hs =>
    (jet.hasDerivAt 1 s (Complex.isometry_ofReal.mapsTo_closedBall y r ((near hs).trans ur))).real_of_complex
  obtain ⟨y', hy', critical⟩ := intermediate_value_Icc (by linarith) cont signs
  replace near := near hy'
  -- So short a move changes the function and its second derivative but little.
  have second : |(F 2 y').re - (F 2 y).re| ≤ M * u := by simpa using jet.taylor_real 2 1 (by omega) near ur
  have value : |(F 0 y').re - ((F 0 y).re + (F 1 y).re * (y' - y) + (F 2 y).re / 2 * (y' - y) ^ 2)| ≤ M * u ^ 3 := by
    simpa [Finset.sum_range_succ] using jet.taylor_real 0 3 (by omega) near ur
  have first : |(F 1 y).re * (y' - y)| ≤ c * u / 2 * u := by rw [abs_mul]; gcongr
  refine ⟨y', near, critical, by linarith [(abs_le.1 second).1], ?_⟩
  linarith [(abs_le.1 value).1, (abs_le.1 first).1, mul_nonneg (hc.le.trans convex) (sq_nonneg (y' - y)),
    mul_le_mul_of_nonneg_right small (sq_nonneg u)]

/-- Going up from a nondegenerate real minimum, the exponent changes like that of a bell. -/
theorem Jet.vertical {s : ℝ} (jet : Jet F y h M) (hc : 0 < c) (hM : 0 < M) (h₁ : h ≤ 1) (small : M * h ≤ c / 4)
    (critical : (F 1 y).re = 0) (convex : c ≤ (F 2 y).re) (s₀ : 0 ≤ s) (sh : s ≤ h) :
    ∃ E : ℂ, F 0 (y + s * Complex.I) = (F 0 y).re + E ∧
      -(M * s) ≤ E.re ∧ E.re ≤ -(c / 4 * s ^ 2) ∧ |E.im| ≤ M * s ^ 3 := by
  have length : ‖s * Complex.I‖ = s := by simp [abs_of_nonneg s₀]
  obtain ⟨R, bound, taylor⟩ : ∃ R : ℂ, ‖R‖ ≤ M * s ^ 3 ∧
      F 0 (y + s * Complex.I) = (F 0 y).re + (R - ((F 2 y).re / 2 * s ^ 2 : ℝ)) := by
    refine ⟨_, (jet.taylor 0 3 (by omega) (length.trans_le sh)).trans_eq (by rw [length]), ?_⟩
    simp [Finset.sum_range_succ, critical, mul_pow]
    ring
  have remainder : M * s ^ 3 ≤ c / 4 * s ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left sh hM.le).trans small) (sq_nonneg s)]
  obtain ⟨lower, upper⟩ := abs_le.1 ((Complex.abs_re_le_norm R).trans (bound.trans remainder))
  have at_least := mul_le_mul_of_nonneg_right convex (sq_nonneg s)
  have at_most : (F 2 y).re * s ^ 2 ≤ M * s :=
    mul_le_mul ((Complex.re_le_norm _).trans (jet.norm_le 2 (by omega) _ (mem_closedBall_self (s₀.trans sh))))
      (pow_le_of_le_one s₀ (sh.trans h₁) two_ne_zero) (sq_nonneg s) hM.le
  refine ⟨_, taylor, ?_⟩
  rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact ⟨by linarith [mul_nonneg hc.le (sq_nonneg s)], by linarith, (Complex.abs_im_le_norm R).trans bound⟩

/-- The integral upwards from a nondegenerate real minimum of the exponent. -/
theorem le_im_integral_critical (ha : 0 < a) (hc : 0 < c) (hM : 0 < M) (hh : h ∈ Ioc 0 1) (small : M * h ≤ c / 4) :
    ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ → ℂ) (y : ℝ) (f : ℂ → ℂ), Jet F y h M → (F 1 y).re = 0 → c ≤ (F 2 y).re →
      ContinuousOn f (closedBall (y : ℂ) h) →
      (∀ q ∈ closedBall (y : ℂ) h, ∃ z : ℂ, f q = z * Complex.exp (N * F 0 q) ∧ a ≤ z.re ∧ ‖z‖ ≤ a⁻¹) →
      exp (N * (F 0 y).re) * (b / N) ≤ (segmentIntegral f y (y + h * Complex.I)).im := by
  obtain ⟨h₀, h₁⟩ := hh
  obtain ⟨b, hb, bell⟩ := le_re_integral_bell (c := c / 4 * h ^ 2) ha (by positivity) hM
  refine ⟨h * b, by positivity, bell.mono fun N bell F y f jet critical convex cont shape => ?_⟩
  have centre : (y : ℂ) ∈ closedBall (y : ℂ) h := mem_closedBall_self h₀.le
  have top : y + h * Complex.I ∈ closedBall (y : ℂ) h := by simp [abs_of_pos h₀]
  have along := segmentIntegral.continuousOn_comp (convex_closedBall _ _) cont centre top
  -- Divided by its size at the minimum, the integrand is a bell.
  have := bell _ (along.const_mul (exp (-(N * (F 0 y).re)) : ℝ)) fun t ht => by
    obtain ⟨z, value, re, norm⟩ := shape _ ((convex_closedBall _ _).add_ofReal_mul_sub_mem centre top ht)
    rw [add_sub_cancel_left, ← mul_assoc (t : ℂ), ← Complex.ofReal_mul] at value ⊢
    have nonneg : 0 ≤ t * h := mul_nonneg ht.1 h₀.le
    have le : t * h ≤ t := mul_le_of_le_one_right ht.1 h₁
    obtain ⟨E, eq, low, high, phase⟩ :=
      jet.vertical hc hM h₁ small critical convex nonneg (mul_le_of_le_one_left h₀.le ht.2)
    refine ⟨z, E, ?_, re, norm, le_trans (by gcongr) low, by linarith, phase.trans (by gcongr)⟩
    rw [value, eq, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [intervalIntegral.integral_const_mul, Complex.re_ofReal_mul, exp_neg, le_inv_mul_iff₀ (exp_pos _)] at this
  rw [segmentIntegral]
  simp only [add_sub_cancel_left] at this ⊢
  rw [mul_assoc (h : ℂ), Complex.im_ofReal_mul, Complex.I_mul_im, mul_div_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left this h₀.le

end DelsarteLimit
