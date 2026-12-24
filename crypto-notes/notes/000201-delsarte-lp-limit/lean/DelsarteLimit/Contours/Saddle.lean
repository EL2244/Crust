import DelsarteLimit.Contours.Deep
import DelsarteLimit.Contours.Descent
import DelsarteLimit.Contours.Laplace

/-! # A saddle contributes a positive amount (Lemma 10.3)

The path starts at the critical point of the perturbed exponent, goes up a short way, steps sideways into the quarter
disc, and then follows a valley to the cut. All but the first piece are exponentially small. The paper finds the
contribution up to a constant factor. We prove only the lower bound, and that up to a factor `N²`. -/

open Set Metric Real Filter

namespace DelsarteLimit

theorem add_mem_closedBall_of_steep (y : ℂ) {v : ℂ} {h : ℝ} (re : 2 * |v.re| ≤ h) (im : v.im = h) :
    y + v ∈ closedBall y (2 * h) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← im]
  exact norm_le_of_steep (im ▸ re)

theorem norm_exp_natCast_mul (N : ℕ) (w : ℂ) : ‖Complex.exp (N * w)‖ = exp (N * w.re) := by simp [Complex.norm_exp]

/-- The integral from a point `y` near a saddle to a point `y + v` at the height `h` above it, if the integrand is at
most `K` at that height. -/
theorem le_im_integral_saddle {a c M h : ℝ} (ha : 0 < a) (hc : 0 < c) (hM : 0 < M) (hh : h ∈ Ioc 0 1)
    (small : M * h ≤ c / 4) : ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ → ℂ) (y K : ℝ) (f : ℂ → ℂ),
      Jet F y (2 * h) M → 2 * c ≤ (F 2 y).re → ‖F 1 y‖ ≤ c * (h / 2) →
      DifferentiableOn ℂ f (closedBall (y : ℂ) (2 * h)) →
      (∀ s : ℝ, (s : ℂ) ∈ closedBall (y : ℂ) (2 * h) → (f s).im = 0) →
      (∀ q ∈ closedBall (y : ℂ) (2 * h), ∃ z : ℂ, f q = z * Complex.exp (N * F 0 q) ∧ a ≤ z.re ∧ ‖z‖ ≤ a⁻¹) →
      (∀ v : ℂ, 2 * |v.re| ≤ h → v.im = h → ‖f (y + v)‖ ≤ K) → ∀ v : ℂ, 2 * |v.re| ≤ h → v.im = h →
      exp (N * ((F 0 y).re - 2 / c * ‖F 1 y‖ ^ 2)) * (b / N) - 4 * K ≤ (segmentIntegral f y (y + v)).im := by
  obtain ⟨b, hb, vertical⟩ := le_im_integral_critical ha hc hM hh small
  obtain ⟨h₀, h₁⟩ := hh
  refine ⟨b, hb, vertical.mono fun N vertical F y K f jet convex flat holo real shape bound v re im => ?_⟩
  have shift : ‖F 1 y‖ / c ≤ h / 2 := (div_le_iff₀' hc).2 flat
  obtain ⟨y', near, critical, convex', value⟩ :=
    jet.exists_critical (u := ‖F 1 y‖ / c) (by positivity) convex (by field_simp) (by linarith) (by nlinarith)
  -- Go along the real axis to the saddle `y'`, which contributes nothing. Then go up, and then across.
  have sub : closedBall (y' : ℂ) h ⊆ closedBall (y : ℂ) (2 * h) :=
    closedBall_subset_closedBall' (by rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]; linarith)
  have disc := convex_closedBall (y : ℂ) (2 * h)
  have m₀ : (y : ℂ) ∈ closedBall (y : ℂ) (2 * h) := mem_closedBall_self (by positivity)
  have m₁ := sub (mem_closedBall_self h₀.le)
  have m₂ : y' + h * Complex.I ∈ closedBall (y : ℂ) (2 * h) := sub (by simp [abs_of_pos h₀])
  have m₃ := add_mem_closedBall_of_steep y re im
  rw [← holo.segmentIntegral_add disc m₀ m₁ m₃, ← holo.segmentIntegral_add disc m₁ m₂ m₃, Complex.add_im,
    Complex.add_im, im_segmentIntegral_ofReal disc real m₀ m₁]
  have up : exp (N * ((F 0 y).re - 2 / c * ‖F 1 y‖ ^ 2)) * (b / N) ≤
      (segmentIntegral f y' (y' + h * Complex.I)).im := by
    refine le_trans ?_ (vertical F y' f (jet.mono (by linarith) le_rfl) critical (by linarith)
      (holo.mono sub).continuousOn fun q hq => shape q (sub hq))
    rw [show 2 * c * (‖F 1 y‖ / c) ^ 2 = 2 / c * ‖F 1 y‖ ^ 2 by field_simp] at value
    gcongr
  have across := segmentIntegral.norm_le (f := f) (a := y' + h * Complex.I) (b := y + v) (C := K) fun t ht => by
    rw [show y' + h * Complex.I + t * (y + v - (y' + h * Complex.I)) = y + ⟨(1 - t) * (y' - y) + t * v.re, h⟩ from
      Complex.ext (by simp; ring) (by simp [im])]
    refine bound _ ?_ rfl
    have := abs_add_le ((1 - t) * (y' - y)) (t * v.re)
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)] at this
    dsimp only
    linarith [mul_le_mul_of_nonneg_left (near.trans shift) (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left re ht.1]
  have length : ‖y + v - (y' + h * Complex.I)‖ ≤ 4 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (y + v) (y' + h * Complex.I) y, mem_closedBall.1 m₂, mem_closedBall.1 m₃]
  linarith [(abs_le.1 ((Complex.abs_im_le_norm _).trans across)).1,
    mul_le_mul_of_nonneg_left length ((norm_nonneg _).trans (bound v re im))]

/-- An exponentially small error does not disturb a main term of order `1 / N`. -/
theorem eventually_error_le {b d C : ℝ} (hb : 0 < b) (hd : 0 < d) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ^ 2 + C * exp (-(N * d)) ≤ b / N := by
  filter_upwards [eventually_div_sq_le (1 + C * 2 / d ^ 2) hb] with N ⟨N₁, large⟩
  have N₀ : (0 : ℝ) < N := by linarith
  have := pow_div_factorial_le_exp _ (mul_pos N₀ hd).le 2
  calc _ ≤ 1 / (N : ℝ) ^ 2 + C * ((N * d) ^ 2 / Nat.factorial 2)⁻¹ := by rw [exp_neg]; gcongr
    _ = (1 + C * 2 / d ^ 2) / N ^ 2 := by rw [Nat.factorial_two, Nat.cast_ofNat]; field
    _ ≤ _ := large

namespace Sheet

variable (U : Sheet) (e : Edge)

theorem monomial_eq_exp_exponent {N j : ℕ} {q : ℂ} (hN : 0 < N) (hj : j ≤ N) (h₀ : U.P₀ e q ≠ 0) (h₁ : U.P₁ e q ≠ 0) :
    U.monomial e N j q = Complex.exp (N * U.exponent e (j / N) 0 q) := by
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [monomial, ← Complex.exp_log h₀, ← Complex.exp_log h₁, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, exponent, Nat.cast_sub hj]
  congr 1
  simp only [iteratedDeriv_zero]
  push_cast
  field_simp

/-- Constants that serve at the saddles of all weights up to `x₁`. We work in the disc of radius `2 h` around a saddle,
and leave it at the height `h` above the real axis. -/
structure SaddleScale (x₁ ρ h c d M B : ℝ) : Prop where
  h_mem : h ∈ Ioc 0 (1 / 4)
  c_pos : 0 < c
  d_pos : 0 < d
  M_pos : 0 < M
  B_pos : 0 < B
  lt_ρ : 2 * h < ρ
  small : (M + 1) * h ≤ c / 4
  inside : ∀ y ∈ Icc (0 : ℝ) 1, closedBall (y : ℂ) (2 * h) ⊆ extendedHalfDisc ρ
  ne_zero : ∀ y ∈ Icc (0 : ℝ) 1, ∀ q ∈ closedBall (y : ℂ) (2 * h), U.P₀ e q ≠ 0 ∧ U.P₁ e q ≠ 0
  /-- `M` bounds the derivatives of the exponents. -/
  jet : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc 0 1, Jet (U.exponent e x) y (2 * h) M
  /-- `B θ` bounds the derivatives of a perturbation of size `θ`. -/
  perturbation : ∀ ψ θ, Regular ρ ψ → (∀ q ∈ extendedHalfDisc ρ, ‖ψ q‖ ≤ θ) →
    ∀ y ∈ Icc (0 : ℝ) 1, Jet (iteratedDeriv · ψ) y (2 * h) (B * θ)
  /-- The second derivative at the saddle is at least `4 c`. -/
  convex : ∀ x ∈ Icc 0 x₁, 4 * c ≤ U.saddleDeriv e 2 x
  /-- Where we leave the disc, we are `d` below the saddle. -/
  descent : ∀ x ∈ Icc 0 x₁, ∀ v : ℂ, 2 * |v.re| ≤ h → v.im = h → U.height e x (U.saddle e x + v) ≤ U.level e x - d

theorem exists_saddleScale {x₁ ρ : ℝ} (hx : x₁ < U.dist e) (hρ : 0 < ρ) :
    ∃ h c d M B, U.SaddleScale e x₁ ρ h c d M B := by
  obtain ⟨r₁, hr₁, M, hM, jet⟩ := U.exists_jet e
  obtain ⟨r₂, hr₂, B, hB, cauchy⟩ := exists_jet_of_bound isOpen_extendedHalfDisc fun _ => ofReal_mem_extendedHalfDisc hρ
  obtain ⟨r₃, hr₃, tube⟩ := exists_tube isOpen_extendedHalfDisc fun _ => ofReal_mem_extendedHalfDisc hρ
  obtain ⟨c, hc, convex⟩ := isCompact_Icc.exists_forall_le'
    ((U.continuousOn_saddleDeriv e 2).mono (Icc_subset_Icc_right hx.le))
    fun x h => U.saddleDeriv_two_pos e ⟨h.1, h.2.trans_lt hx⟩
  obtain ⟨c', hc', r₄, hr₄, descent⟩ := U.descent_of_lt e hx
  obtain ⟨h, h₀, small⟩ := exists_between (by positivity :
    0 < min (r₁ / 2) (min (r₂ / 2) (min (r₃ / 2) (min r₄ (min (ρ / 2) (min (1 / 4) (c / 4 / 4 / (M + 1))))))))
  simp only [lt_min_iff] at small
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := small
  exact ⟨h, c / 4, c' * h ^ 2, M, B, {
    h_mem := ⟨h₀, h₆.le⟩
    c_pos := by positivity
    d_pos := by positivity
    M_pos := hM
    B_pos := hB
    lt_ρ := by linarith
    small := ((lt_div_iff₀' (by positivity)).1 h₇).le
    inside y hy := (closedBall_subset_closedBall (by linarith)).trans (tube y hy)
    ne_zero y hy q hq := (jet y hy).2 q (closedBall_subset_closedBall (by linarith) hq)
    jet y hy x hx := ((jet y hy).1 x hx).mono (by simp; linarith) le_rfl
    perturbation ψ θ hψ bound y hy :=
      (cauchy ψ θ hψ.differentiableOn hψ.im_eq_zero bound y hy).mono (by simp; linarith) le_rfl
    convex x hx := by linarith [convex x hx]
    descent x hx v re im := by simpa only [im] using descent x hx v (im ▸ re) (im ▸ h₄.le) }⟩

variable {U e} in
/-- The integral of a perturbed term from its saddle to the point where the path leaves the disc. -/
theorem SaddleScale.le_im_integral {x₁ ρ h c d M B a θ : ℝ} (S : U.SaddleScale e x₁ ρ h c d M B) (hx₁ : x₁ < U.dist e)
    (ha : 0 < a) (θ₁ : B * θ ≤ 1) (θ₂ : B * θ ≤ c * (h / 2)) :
    ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc 0 x₁, ∀ ψ f : ℂ → ℂ, Regular ρ ψ → (∀ q ∈ extendedHalfDisc ρ, ‖ψ q‖ ≤ θ) →
      Regular ρ f → (∀ q ∈ closedBall (U.saddle e x : ℂ) (2 * h),
        ∃ z : ℂ, f q = z * Complex.exp (N * (U.exponent e x 0 q + ψ q)) ∧ a ≤ z.re ∧ ‖z‖ ≤ a⁻¹) →
      ∀ v : ℂ, 2 * |v.re| ≤ h → v.im = h →
      exp (N * (U.level e x + (ψ (U.saddle e x)).re - 2 / c * ‖deriv ψ (U.saddle e x)‖ ^ 2)) * (b / N) -
        4 * (a⁻¹ * exp (N * (U.level e x + θ - d / 2))) ≤ (segmentIntegral f (U.saddle e x) (U.saddle e x + v)).im := by
  obtain ⟨⟨h₀, h₁⟩, hc, hd, hM, -⟩ := id S
  obtain ⟨b, hb, main⟩ := le_im_integral_saddle (M := M + 1) ha hc (by positivity) ⟨h₀, by linarith⟩ S.small
  refine ⟨b, hb, main.mono fun N main x hx ψ f hψ small hf shape v re im => ?_⟩
  have light : x ∈ Icc 0 (U.dist e) := ⟨hx.1, hx.2.trans hx₁.le⟩
  have hy := U.saddle_mem e light
  have sub := S.inside _ hy
  have jet := S.perturbation ψ θ hψ small _ hy
  have bound (i) (hi : i ≤ 4) := jet.norm_le i hi _ (mem_closedBall_self (by positivity))
  have critical : U.exponent e x 1 (U.saddle e x) = 0 := by simp [U.exponent_one e x hy, U.saddleWeight_saddle e light]
  -- The perturbed exponent is still convex at the saddle, and nearly flat.
  have convex : 2 * c ≤ U.saddleDeriv e 2 x + (iteratedDeriv 2 ψ (U.saddle e x)).re := by
    linarith [S.convex x hx, (abs_le.1 ((Complex.abs_re_le_norm _).trans (bound 2 (by omega)))).1,
      mul_le_mul_of_nonneg_left h₁ hc.le]
  have flat : ‖U.exponent e x 1 (U.saddle e x) + iteratedDeriv 1 ψ (U.saddle e x)‖ ≤ c * (h / 2) := by
    rw [critical, zero_add]
    exact (bound 1 (by omega)).trans θ₂
  -- At the height `h`, the integrand is exponentially smaller than at the saddle.
  have above (v : ℂ) (re : 2 * |v.re| ≤ h) (im : v.im = h) :
      ‖f (U.saddle e x + v)‖ ≤ a⁻¹ * exp (N * (U.level e x + θ - d / 2)) := by
    have mem := add_mem_closedBall_of_steep (U.saddle e x) re im
    obtain ⟨z, eq, -, norm⟩ := shape _ mem
    have low : U.height e x (U.saddle e x + v) + (ψ (U.saddle e x + v)).re ≤ U.level e x + θ - d / 2 := by
      linarith [S.descent x hx v re im, (Complex.re_le_norm _).trans (small _ (sub mem))]
    rw [eq, norm_mul, norm_exp_natCast_mul, Complex.add_re, re_exponent_zero]
    exact mul_le_mul norm (exp_le_exp.2 (mul_le_mul_of_nonneg_left low N.cast_nonneg)) (exp_pos _).le (by positivity)
  have := main (fun i q => U.exponent e x i q + iteratedDeriv i ψ q) _ _ f
    ((S.jet _ hy x (U.light_mem_unit e light)).add (jet.mono (by simp) θ₁)) convex flat (hf.differentiableOn.mono sub)
    (fun s hs => hf.im_eq_zero s (sub hs)) (by simpa only [iteratedDeriv_zero] using shape) above v re im
  simpa only [critical, zero_add, iteratedDeriv_one, iteratedDeriv_zero, Complex.add_re, re_exponent_zero,
    ← U.level_light e light.2] using this

/-- The flux of a light term is positive, and of the size of the term at its saddle. This survives a small perturbation
`ψ` of the exponent, and a bounded amplitude with positive real part. The perturbation moves the saddle, which costs a
multiple of `|ψ'|²` in the exponent. -/
theorem le_flux {x₁ ρ a : ℝ} (hx : x₁ < U.dist e) (hρ : 0 < ρ) (ha : 0 < a) :
    ∃ θ > 0, ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, j ≤ x₁ * N → ∀ ψ amp f : ℂ → ℂ,
      Regular ρ ψ → (∀ q ∈ extendedHalfDisc ρ, ‖ψ q‖ ≤ θ) →
      Admissible U.σ ρ f → (∀ q ∈ quarter, ‖f q‖ ≤ a⁻¹ * exp (θ * N) * ‖U.monomial e N j q‖) →
      (∀ q ∈ ball (U.saddle e (j / N) : ℂ) ρ,
        f q = amp q * Complex.exp (N * ψ q) * U.monomial e N j q ∧ a ≤ (amp q).re ∧ ‖amp q‖ ≤ a⁻¹) →
      exp (N * (U.level e (j / N) + (ψ (U.saddle e (j / N))).re - C * ‖deriv ψ (U.saddle e (j / N))‖ ^ 2)) /
        N ^ 2 ≤ flux U.σ f := by
  -- First the disc around the saddle, then the size `θ` of the perturbation, and then `N`.
  obtain ⟨h, c, d, M, B, S⟩ := U.exists_saddleScale e hx hρ
  obtain ⟨⟨h₀, h₁⟩, hc, hd, -, hB, -⟩ := id S
  obtain ⟨L, hL, valley⟩ := U.fluxFrom_le_of_deep e hd
  obtain ⟨θ, hθ, small⟩ :=
    exists_pos_mul_lt (show 0 < min (min 1 (c * (h / 2))) (min (d / 8) (c * d / 16)) by positivity) (B + 1)
  simp only [lt_min_iff] at small
  obtain ⟨⟨θ₁, θ₂⟩, θ₃, θ₄⟩ := small
  have Bθ := mul_pos hB hθ
  obtain ⟨b, hb, near⟩ := S.le_im_integral (θ := θ) hx ha (by linarith) (by linarith)
  refine ⟨θ, hθ, 2 / c, by positivity, ?_⟩
  filter_upwards [near, eventually_error_le (d := d / 8) (C := (4 + L) * a⁻¹) hb (by positivity) (by positivity),
    eventually_gt_atTop 0] with N near error hN j hj ψ amp f hψ small hf dominated shape
  have N₀ : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hx₁ : (j / N : ℝ) ∈ Icc 0 x₁ := ⟨by positivity, (div_le_iff₀ N₀).2 hj⟩
  have light : (j / N : ℝ) ∈ Icc 0 (U.dist e) := ⟨hx₁.1, hx₁.2.trans hx.le⟩
  have monomial {q} := U.monomial_eq_exp_exponent e (j := j) (q := q) hN
    (Nat.cast_le.1 ((div_le_one N₀).1 (U.light_mem_unit e light).2))
  generalize (j / N : ℝ) = x at *
  have hy := U.saddle_mem e light
  -- The path goes from the saddle to the end of a slant, and from there along a valley.
  obtain ⟨s, inward⟩ := exists_slantsInward (U.saddle e x)
  have steep := inward.steep h₀.le
  have hp := inward.mem_quarter hy ⟨h₀.le, h₁⟩
  replace shape (q) (hq : q ∈ closedBall (U.saddle e x : ℂ) (2 * h)) :
      ∃ z : ℂ, f q = z * Complex.exp (N * (U.exponent e x 0 q + ψ q)) ∧ a ≤ z.re ∧ ‖z‖ ≤ a⁻¹ := by
    obtain ⟨ne₀, ne₁⟩ := S.ne_zero _ hy q hq
    obtain ⟨eq, amplitude⟩ := shape q (closedBall_subset_ball S.lt_ρ hq)
    exact ⟨amp q, by rw [eq, monomial ne₀ ne₁, mul_add, Complex.exp_add]; ring, amplitude⟩
  specialize near x hx₁ ψ f hψ small hf.toRegular shape ⟨s * h, h⟩ steep rfl
  have in_valley (q) (hq : q ∈ quarter) (deep : U.height e x q ≤ U.level e x - d / 2) :
      ‖f q‖ ≤ a⁻¹ * exp (N * (U.level e x + θ - d / 2)) := by
    refine (dominated q hq).trans ?_
    rw [monomial (U.P₀_ne_zero e hq) (U.P₁_ne_zero e q hq), norm_exp_natCast_mul, re_exponent_zero, mul_assoc,
      ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left deep N₀.le])) (by positivity)
  have far := valley x light _ hp (S.descent x hx₁ _ steep rfl) _ _ f _ (hf.integrand hρ) in_valley
  -- The perturbation is so small that the main term still outweighs the rest, by a factor `e^(N d / 8)`.
  generalize U.saddle e x = y at hy hp near far ⊢
  have flat : ‖deriv ψ y‖ ≤ B * θ := iteratedDeriv_one (f := ψ) ▸
    (S.perturbation ψ θ hψ small y hy).norm_le 1 (by omega) _ (mem_closedBall_self (by positivity))
  have loss : 2 / c * ‖deriv ψ y‖ ^ 2 ≤ d / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith [pow_le_of_le_one (norm_nonneg (deriv ψ y)) (by linarith) two_ne_zero]
  have gap : U.level e x + θ - d / 2 ≤ U.level e x + (ψ y).re - 2 / c * ‖deriv ψ y‖ ^ 2 - d / 8 := by
    linarith [(abs_le.1 ((Complex.abs_re_le_norm _).trans (small y (ofReal_mem_extendedHalfDisc hρ hy)))).1]
  generalize U.level e x + (ψ y).re - 2 / c * ‖deriv ψ y‖ ^ 2 = m at near gap ⊢
  have outweighs : exp (N * (U.level e x + θ - d / 2)) ≤ exp (N * m) * exp (-(N * (d / 8))) := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left gap N₀.le])
  rw [hf.flux_eq hρ U.σ_mem hy,
    (hf.integrand hρ).fluxFrom_eq_add U.σ_mem (ofReal_mem_region hy hy) (mem_region_unit hp), ← mul_one_div]
  linarith [(abs_le.1 far).1, mul_le_mul_of_nonneg_left outweighs (show 0 ≤ (4 + L) * a⁻¹ by positivity),
    mul_le_mul_of_nonneg_left error (exp_pos (N * m)).le]

end Sheet

end DelsarteLimit
