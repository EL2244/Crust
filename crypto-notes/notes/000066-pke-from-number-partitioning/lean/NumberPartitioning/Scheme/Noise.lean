import NumberPartitioning.Scheme.Basic
import NumberPartitioning.Scheme.Circle

/-!
# The Fourier series of the noise

The probabilities `P_t(b)` form a trigonometric polynomial of degree `2k`, whose coefficients `c_h` are the correlations of
the amplitude `f` with its shifts. We have `c_0 = 1`, so `P_t` is a distribution, and `c_1 = cos (π / (2k + 2))`.
-/

noncomputable section
namespace NumberPartitioning.Parameters
open Real Finset
open scoped FourierTransform
open ZMod (stdAddChar)
variable (P : Parameters)

/-- The integers from `-k` to `k`. -/
abbrev window : Finset ℤ := Icc (-P.k : ℤ) P.k

/-- The integers from `-2k` to `2k`. -/
abbrev frequencies : Finset ℤ := Icc (-(2 * P.k) : ℤ) (2 * P.k)

/-- The coefficient `c_h = Σ f(x) f(x - h)`. -/
def correlation (h : ℤ) : ℝ := ∑ x ∈ P.window, ∑ y ∈ P.window, if x - y = h then P.f x * P.f y else 0

/-! ## The amplitude -/

/-- The cosine vanishes just outside the window. -/
theorem f_edge : P.f (P.k + 1) = 0 := by
  have angle : π * ((P.k + 1 : ℤ) : ℝ) / (2 * P.k + 2) = π / 2 := by push_cast; field_simp
  rw [f, angle, cos_pi_div_two, zero_div]

theorem f_neg (x : ℤ) : P.f (-x) = P.f x := by rw [f, f, Int.cast_neg, mul_neg, neg_div, cos_neg]

/-- Two points a quarter of a period apart together have weight `1 / (k + 1)`. -/
theorem f_sq_add (x : ℤ) : P.f (x - (P.k + 1)) ^ 2 + P.f x ^ 2 = 1 / (P.k + 1) := by
  have angle : π * ((x - (P.k + 1) : ℤ) : ℝ) / (2 * P.k + 2) = π * x / (2 * P.k + 2) - π / 2 := by push_cast; field_simp
  rw [f, f, angle, cos_sub_pi_div_two, div_pow, div_pow, ← add_div, sin_sq_add_cos_sq, sq_sqrt (by positivity)]

theorem sum_f_sq : ∑ x ∈ P.window, P.f x ^ 2 = 1 := by
  have halves : insert (-(P.k + 1) : ℤ) P.window = (Icc (0 : ℤ) P.k).image (· - (P.k + 1 : ℤ)) ∪ Icc (0 : ℤ) P.k := by
    ext x
    simp only [mem_insert, mem_union, mem_image, mem_Icc, sub_eq_iff_eq_add, exists_eq_right]
    omega
  have apart : Disjoint ((Icc (0 : ℤ) P.k).image (· - (P.k + 1 : ℤ))) (Icc (0 : ℤ) P.k) := by
    simp only [disjoint_left, mem_image, mem_Icc]
    omega
  have count : #(Icc (0 : ℤ) P.k) = P.k + 1 := by rw [Int.card_Icc]; omega
  calc ∑ x ∈ P.window, P.f x ^ 2 = ∑ x ∈ insert (-(P.k + 1) : ℤ) P.window, P.f x ^ 2 := by
        rw [sum_insert (by rw [mem_Icc]; omega), f_neg, f_edge]; ring
    _ = ∑ x ∈ Icc (0 : ℤ) P.k, (P.f (x - (P.k + 1)) ^ 2 + P.f x ^ 2) := by
        rw [halves, sum_union apart, sum_image fun _ _ _ _ h => sub_left_injective h, sum_add_distrib]
    _ = 1 := by
        simp only [f_sq_add, sum_const, count, nsmul_eq_mul]
        push_cast
        field_simp

theorem f_recurrence (x : ℤ) : P.f (x - 1) + P.f (x + 1) = 2 * cos (π / (2 * P.k + 2)) * P.f x := by
  simp only [f, Int.cast_sub, Int.cast_add, Int.cast_one, mul_sub, mul_add, mul_one, sub_div, add_div, cos_sub, cos_add]
  ring

/-! ## The first coefficients -/

theorem correlation_neg (h : ℤ) : P.correlation (-h) = P.correlation h := by
  rw [correlation, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (by omega) (mul_comm _ _) rfl

theorem correlation_of_small {h : ℤ} (small : -1 ≤ h ∧ h ≤ 1) : P.correlation h = ∑ x ∈ P.window, P.f x * P.f (x - h) := by
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single (x - h) (fun y _ hy => ite_eq_right (by omega)), ite_eq_left (by omega)]
  intro outside
  rw [mem_Icc] at hx outside
  obtain edge | edge : x - h = P.k + 1 ∨ x - h = -(P.k + 1) := by omega
  all_goals simp only [edge, f_neg, f_edge, mul_zero, ite_self]

theorem correlation_zero : P.correlation 0 = 1 := by
  simpa only [P.correlation_of_small (h := 0) (by omega), sub_zero, sq] using P.sum_f_sq

theorem correlation_one : P.correlation 1 = cos (π / (2 * P.k + 2)) := by
  have both : P.correlation 1 + P.correlation (-1) = 2 * cos (π / (2 * P.k + 2)) * ∑ x ∈ P.window, P.f x ^ 2 := by
    rw [P.correlation_of_small (by omega), P.correlation_of_small (by omega), ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sub_neg_eq_add, ← mul_add, f_recurrence]
    ring
  rw [correlation_neg, sum_f_sq] at both
  linarith

/-! ## The series -/

/-- The Fourier series of `P_t`. -/
theorem blur_eq_sum (t : ℝ) (b : ZMod P.p) : (P.blur t b : ℂ) =
    (∑ h ∈ P.frequencies, P.correlation h * ((𝐞 (h * t) : ℂ) * stdAddChar (-((h : ZMod P.p) * b)))) / P.p := by
  simp only [← fourierChar_mul_sub_position]
  rw [blur, ← Complex.normSq_eq_norm_sq, Complex.ofReal_div, ← Complex.mul_conj, map_sum, sum_mul_sum]
  refine congrArg₂ _ ?_ (Complex.ofReal_natCast _)
  simp only [correlation, Complex.ofReal_sum, sum_mul]
  rw [sum_comm (s := P.frequencies)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_Icc] at hx hy
  rw [sum_eq_single_of_mem (x - y) (by rw [mem_Icc]; omega) fun h _ ne => by simp [ne.symm], ite_eq_left rfl,
    map_mul (starRingEnd ℂ), Complex.conj_ofReal, Circle.starRingEnd_addChar, Int.cast_sub, sub_mul,
    sub_eq_add_neg (x * _ : ℝ), AddChar.map_add_eq_mul, Circle.coe_mul, Complex.ofReal_mul]
  ring

/-- As `p > 4k`, the frequencies are distinct modulo `p`, and each coefficient can be read off. -/
theorem sum_blur_mul {h : ℤ} (hh : h ∈ P.frequencies) (t : ℝ) :
    ∑ b, P.blur t b * stdAddChar ((h : ZMod P.p) * b) = P.correlation h * (𝐞 (h * t) : ℂ) := by
  have orthogonal (g : ℤ) (hg : g ∈ P.frequencies) :
      ∑ b, stdAddChar (-((g : ZMod P.p) * b)) * stdAddChar ((h : ZMod P.p) * b) = if h = g then (P.p : ℂ) else 0 := by
    have same : ((h - g : ℤ) : ZMod P.p) = 0 ↔ h = g := by
      rw [mem_Icc] at hh hg
      refine ⟨fun zero => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 zero) ?_), fun eq => by simp [eq]⟩
      have := P.k_pos
      rw [p]
      omega
    have total := AddChar.sum_mulShift ((h - g : ℤ) : ZMod P.p) (ZMod.isPrimitive_stdAddChar P.p)
    simp only [same, ZMod.card] at total
    refine Eq.trans (sum_congr rfl fun b _ => ?_) (total.trans (by split_ifs <;> simp))
    rw [← AddChar.map_add_eq_mul]
    exact congrArg _ (by push_cast; ring)
  simp only [blur_eq_sum, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc]
  rw [sum_comm, sum_congr rfl fun g hg => by rw [← mul_sum, ← mul_sum, orthogonal g hg]]
  simp only [mul_ite, mul_zero, sum_ite_eq, ite_eq_left hh]
  rw [← mul_assoc, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (NeZero.ne P.p))]

theorem sum_blur (t : ℝ) : ∑ b, P.blur t b = 1 := by
  have := P.sum_blur_mul (h := 0) (by rw [mem_Icc]; omega) t
  apply Complex.ofReal_injective
  simpa [correlation_zero] using this

/-- The numbers `P_t(b)` are the probabilities of a distribution. -/
theorem mass_noise (t : ℝ) : (P.noise t).mass = P.blur t :=
  Classical.epsilon_spec (p := fun μ : Law (ZMod P.p) => μ.mass = P.blur t)
    ⟨.ofMass (P.blur t) (fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (P.sum_blur t),
      funext (Law.mass_ofMass _ _ _)⟩

/-- The characteristic function of the noise. -/
theorem cex_noise {h : ℤ} (hh : h ∈ P.frequencies) (t : ℝ) :
    ((P.noise t).cex fun b => stdAddChar ((h : ZMod P.p) * b)) = P.correlation h * (𝐞 (h * t) : ℂ) := by
  rw [Law.cex_eq_sum_mass, mass_noise, P.sum_blur_mul hh]

theorem abs_correlation_le {h : ℤ} (hh : h ∈ P.frequencies) : |P.correlation h| ≤ 1 := by
  have := (P.noise 0).norm_cex_le fun b => stdAddChar ((h : ZMod P.p) * b)
  simpa [P.cex_noise hh, AddChar.norm_apply] using this

end NumberPartitioning.Parameters
