import DelsarteLimit.Erasing.Forms

/-! # A ripple of nearly a given frequency gives one of exactly that frequency

At a fixed frequency, the strength of the ripple is the modulus of a polynomial of degree `N` in the weight. A change of
frequency amounts to a complex change of weight, and a polynomial that is exponentially small on a segment is
exponentially small near it. The paper does without this step, since its Theorem 13.1 covers the nearby frequencies
too. -/

open Finset Real Filter Topology ComplexConjugate

namespace DelsarteLimit

variable {N : ℕ}

/-- Every complex number is the mean of a point of the unit disc and its inverse. -/
theorem exists_eq_mean_inverse (w : ℂ) : ∃ z z' : ℂ, ‖z‖ ≤ 1 ∧ z * z' = 1 ∧ z + z' = 2 * w := by
  obtain ⟨s, square⟩ := IsAlgClosed.exists_eq_mul_self (w ^ 2 - 1)
  have product : (w + s) * (w - s) = 1 := by linear_combination square
  rcases le_total ‖w + s‖ 1 with h | h
  · exact ⟨_, _, h, product, by ring⟩
  · refine ⟨_, _, ?_, (mul_comm _ _).trans product, by ring⟩
    exact (le_mul_of_one_le_left (norm_nonneg _) h).trans_eq (by rw [← norm_mul, product, norm_one])

/-- Bernstein's lemma: away from a segment, a polynomial grows at most exponentially in its degree. -/
theorem norm_binaryForm_le_of_segment (c : Fin (N + 1) → ℝ) (u : ℂ) {x₀ r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : ℝ, |x - x₀| ≤ r → ‖binaryForm c (1 - x) (x * u)‖ ≤ M) (w : ℂ) :
    ‖binaryForm c (1 - (x₀ + r * w)) ((x₀ + r * w) * u)‖ ≤ (2 * ‖w‖ + 1) ^ N * M := by
  -- Put `w = (z + 1/z) / 2` and clear the denominators. The unit circle goes to the segment.
  obtain ⟨g, hg, value⟩ : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z z' w : ℂ, z * z' = 1 → z + z' = 2 * w →
      binaryForm c (1 - (x₀ + r * w)) ((x₀ + r * w) * u) = z' ^ N * g z := by
    refine ⟨fun z => binaryForm c (z - (x₀ * z + r * ((z ^ 2 + 1) / 2))) (u * (x₀ * z + r * ((z ^ 2 + 1) / 2))),
      by unfold binaryForm; fun_prop, fun z z' w product mean => ?_⟩
    have point : z' * (x₀ * z + r * ((z ^ 2 + 1) / 2)) = x₀ + r * w := by
      linear_combination (x₀ + r * z / 2) * product + r / 2 * mean
    rw [← binaryForm_mul, mul_sub, mul_left_comm z' u, point, mul_comm z' z, product, mul_comm u]
  have circle (z : ℂ) (hz : ‖z‖ = 1) : ‖g z‖ ≤ M := by
    have small := h (x₀ + r * z.re) (by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr ((Complex.abs_re_le_norm z).trans hz.le))
    rwa [Complex.ofReal_add, Complex.ofReal_mul,
      value z (conj z) _ (by simp [Complex.mul_conj', hz]) (by simp [Complex.add_conj]),
      norm_mul, norm_pow, Complex.norm_conj, hz, one_pow, one_mul] at small
  -- By the maximum principle, the bound on the circle holds inside it too.
  obtain ⟨z, z', inside, product, mean⟩ := exists_eq_mean_inverse w
  have disc : ‖g z‖ ≤ M := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 1) Metric.isBounded_ball
    hg.diffContOnCl (by simpa [frontier_ball] using circle) (by simpa [closure_ball] using inside)
  have outside : ‖z'‖ ≤ 2 * ‖w‖ + 1 := by
    rw [eq_sub_of_add_eq' mean]
    exact (norm_sub_le _ _).trans (by simpa using inside)
  rw [value z z' w product mean, norm_mul, norm_pow]
  gcongr

/-- The strength of a ripple is the modulus of a homogeneous polynomial. -/
theorem exists_ripple_eq_binaryForm (N : ℕ) (A : ℕ → ℝ) :
    ∃ c : Fin (N + 1) → ℝ, ∀ x θ : ℝ, ripple N A x θ = ‖binaryForm c (1 - x) (x * Complex.exp (θ * Complex.I))‖ := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ w, c w = if w = 0 then 0 else N.choose w * (A w / binomialEntry N A w) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨fun w => c w, fun x θ => ?_⟩
  rw [ripple, binaryForm, ← sum_range fun w => c w * ((1 - x : ℂ) ^ (N - w) * (x * Complex.exp (θ * Complex.I)) ^ w),
    show range (N + 1) = insert 0 (Icc 1 N) by ext; simp; omega,
    sum_insert (by simp), hc 0, ite_eq_left rfl, Complex.ofReal_zero, zero_mul, zero_add]
  refine congrArg _ (sum_congr rfl fun w hw => ?_)
  rw [hc, ite_eq_right (Nat.ne_of_gt (mem_Icc.1 hw).1), mul_assoc (w : ℂ), Complex.exp_nat_mul, mul_pow]
  push_cast
  ring

/-- A ripple close to the weight `x₀ N` and the frequency `θ₀` gives one almost as strong whose frequency is exactly
`θ₀`. -/
theorem exists_ripple_at_frequency (x₀ θ₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ d > 0, ∀ N > 0, ∀ (A : ℕ → ℝ) (x θ : ℝ), |x - x₀| < d → |θ - θ₀| < d → exp (-(c / 2) * (N : ℕ)) ≤ ripple N A x θ →
      ∃ y, |y - x₀| ≤ c ∧ exp (-c * N) < ripple N A y θ₀ := by
  -- The point `(1 - x, x e^(iθ))` is a multiple of a point `(1 - y, y e^(iθ₀))`, with `y` complex and close to `x₀`.
  let turned (s : ℝ × ℝ) : ℂ := s.1 * Complex.exp ((s.2 - θ₀) * Complex.I)
  let scale (s : ℝ × ℝ) : ℂ := 1 - s.1 + turned s
  obtain ⟨d, hd, near⟩ : ∃ d > 0, ∀ ⦃s⦄, dist s (x₀, θ₀) < d →
      0 < ‖scale s‖ ∧ 2 * ‖(turned s - scale s * x₀) / c‖ + ‖scale s‖ < exp (c / 2) := by
    have h₁ : Continuous fun s => ‖scale s‖ := by simp only [scale, turned]; fun_prop
    have h₂ : Continuous fun s => 2 * ‖(turned s - scale s * x₀) / c‖ + ‖scale s‖ := by
      simp only [scale, turned]; fun_prop
    exact Metric.eventually_nhds_iff.1 (((h₁.tendsto _).eventually (lt_mem_nhds (by simp [scale, turned]))).and
      ((h₂.tendsto _).eventually (gt_mem_nhds (by simpa [scale, turned] using half_pos hc))))
  refine ⟨d, hd, fun N hN A x θ hx hθ strong => ?_⟩
  by_contra! faint
  obtain ⟨pos, close⟩ := near (s := (x, θ)) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hx hθ)
  have first : (1 - x : ℂ) = scale (x, θ) - turned (x, θ) := (add_sub_cancel_right _ _).symm
  have second : x * Complex.exp (θ * Complex.I) = turned (x, θ) * Complex.exp (θ₀ * Complex.I) := by
    simp only [turned]
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, sub_add_cancel]
  generalize scale (x, θ) = t at pos close first
  generalize turned (x, θ) = v at close first second
  obtain ⟨w, hw⟩ : ∃ w, (v - t * x₀) / c = t * w := ⟨_, (mul_div_cancel₀ _ (norm_pos_iff.1 pos)).symm⟩
  have multiple : v = t * (x₀ + c * w) := by linear_combination (div_eq_iff (Complex.ofReal_ne_zero.2 hc.ne')).1 hw
  -- If all the nearby ripples of frequency `θ₀` were faint, Bernstein's lemma would make ours faint too.
  obtain ⟨a, ha⟩ := exists_ripple_eq_binaryForm N A
  rw [hw, norm_mul] at close
  rw [ha, first, second, multiple, ← mul_one_sub, mul_assoc t, binaryForm_mul, norm_mul, norm_pow] at strong
  refine not_lt.2 strong ?_
  calc _ ≤ ‖t‖ ^ N * ((2 * ‖w‖ + 1) ^ N * exp (-c * N)) :=
        mul_le_mul_of_nonneg_left (norm_binaryForm_le_of_segment a _ hc.le (fun y hy => ha y θ₀ ▸ faint y hy) w)
          (by positivity)
    _ = (‖t‖ * (2 * ‖w‖ + 1)) ^ N * exp (-c * N) := by rw [mul_pow, mul_assoc]
    _ < exp (c / 2) ^ N * exp (-c * N) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by positivity) (Nat.ne_of_gt hN)) (exp_pos _)
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring

end DelsarteLimit
